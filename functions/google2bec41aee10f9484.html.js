export const onRequest = () =>
  new Response("google-site-verification: google2bec41aee10f9484.html", {
    headers: { "content-type": "text/html; charset=utf-8" },
  });
