/** @type {import('next').NextConfig} */
const nextConfig = {
  // vinext's copy of a page in each isolate is served stale while it re-renders (stale-while-revalidate), by default
  // for up to a year: a quiet isolate could hand an hours-old page to a client-side navigation. After 15 minutes the
  // copy is dropped and the page rendered afresh instead. (HTML documents are cached by worker/entry.ts.)
  expireTime: 900,
  // Crawlers get the metadata (title, description, canonical, robots) in the <head> of the HTML, not streamed into a
  // hidden <div> at the end of the body, which is the default for browsers and for Googlebot. A rel=canonical outside
  // <head> is ignored by Google in the HTML it fetches. Also, worker/entry.ts keeps ONE copy of each page for all crawlers
  // (its CRAWLER pattern): with the default, Bingbot got Googlebot's streamed copy, or the reverse, depending on which
  // came first. Hence: Next's list of HTML-limited bots, plus every user agent the worker treats as a crawler.
  htmlLimitedBots: new RegExp(String.raw`(?:^|[^\w-])[\w-]+-Google|Google-[\w-]+|Chrome-Lighthouse|Slurp|DuckDuckBot|baiduspider|yandex|sogou|bitlybot|tumblr|vkShare|quora link preview|redditbot|ia_archiver|Bingbot|BingPreview|applebot|facebookexternalhit|facebookcatalog|meta-externalagent|meta-externalfetcher|Twitterbot|LinkedInBot|Slackbot|Discordbot|WhatsApp|SkypeUriPreview|Yeti|googleweblight|Googlebot|(?<!cu)bot\b|bot\/|crawler|spider|bytespider|petalbot|semrush|ahrefs|gptbot|claudebot|perplexity|ccbot|amazonbot|elevenlabs`, "i"),
  // The agent brief reads the upstream Lean snapshot with fs at request time: ship it with that function.
  outputFileTracingIncludes: {
    "/p/[id]/agent.txt": ["./data/fc_files.json.gz"],
  },
};

export default nextConfig;
