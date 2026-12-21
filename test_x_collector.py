import unittest
from unittest.mock import AsyncMock, Mock, patch

import httpx

import x_collector as x


class CollectorTests(unittest.IsolatedAsyncioTestCase):
    def setUp(self):
        backend = patch.object(x, "X_BACKEND", "auto")
        backend.start()
        self.addCleanup(backend.stop)
        self.http = AsyncMock()
        self.collector = x.XCollector("unused", Mock(), {}, self.http, apify_client=Mock())

    async def test_gone_fails_run_without_switching_or_sending_more_queries(self):
        self.http.get.return_value = httpx.Response(410, json={"code": "service_discontinued"})
        with self.assertRaisesRegex(x.FatalAPIError, "410"):
            await self.collector.fetch_page({"query": "first"})
        self.assertIn("410", self.collector.fatal)
        self.assertEqual(self.collector.backend, "twitterapi")
        self.assertIsNone(await self.collector.fetch_page({"query": "second"}))
        self.http.get.assert_awaited_once()

    async def test_gone_after_first_page_does_not_look_like_completed_pagination(self):
        self.http.get.side_effect = [
            httpx.Response(200, json={"tweets": [{"id": "1"}], "has_next_page": True, "next_cursor": "c"}),
            httpx.Response(410),
        ]
        with patch.object(x, "MAX_PAGES", 2), patch.object(x.asyncio, "sleep", new_callable=AsyncMock):
            pages = self.collector.pages_twitterapi("test", x.now_utc())
            self.assertEqual(await anext(pages), [{"id": "1"}])
            with self.assertRaises(x.FatalAPIError):
                await anext(pages)
        self.assertEqual(self.http.get.await_args.kwargs["params"]["cursor"], "c")

    async def test_existing_credit_fallback(self):
        self.http.get.return_value = httpx.Response(402)
        with self.assertRaises(x.SwitchBackend):
            await self.collector.fetch_page({})
        self.assertEqual(self.collector.backend, "apify")
        self.assertIsNone(self.collector.fatal)

    async def test_empty_search_is_still_valid(self):
        self.http.get.return_value = httpx.Response(200, json={"tweets": []})
        self.assertEqual(await self.collector.fetch_page({}), {"tweets": []})
        self.assertIsNone(self.collector.fatal)
