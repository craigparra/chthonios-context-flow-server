
/** A reply as the web's own response: no header but its own, and no body where it has none. */
function respond(reply) {
  const headers = new Headers();
  if (reply.type !== null) headers.set("content-type", reply.type);
  if (reply.allow !== null) headers.set("allow", reply.allow);
  return new Response(reply.body, { status: reply.status, headers });
}

/** A route's handler: the operation, served from the web's own request. */
function route(spec) {
  return async (c) => {
    const request = c.req.raw;
    return respond(await serve(spec, {
      contentType: request.headers.get("content-type"),
      accept: request.headers.get("accept"),
      query: queryOf(request.url),
      body: async () => new Uint8Array(await request.arrayBuffer()),
    }));
  };
}
