
/** The bytes of a request's body, as they were sent. */
async function bytesOf(req) {
  // A deployment that limits a body's size reads it first, with express.raw, and leaves the bytes here.
  if (req.body instanceof Uint8Array) return req.body;
  if (req.body !== undefined) {
    throw new Error("something read the request's body before the API did, and kept no bytes: mount the API before any body parser but express.raw");
  }
  const parts = [];
  let size = 0;
  for await (const part of req) {
    parts.push(part);
    size += part.length;
  }
  const all = new Uint8Array(size);
  let at = 0;
  for (const part of parts) {
    all.set(part, at);
    at += part.length;
  }
  return all;
}

/** Writes a reply as it is: no header but its own, and no body where it has none. */
function send(res, reply) {
  res.statusCode = reply.status;
  if (reply.type !== null) res.setHeader("content-type", reply.type);
  if (reply.allow !== null) res.setHeader("allow", reply.allow);
  if (reply.body === null) {
    res.end();
    return;
  }
  res.setHeader("content-length", reply.body.length);
  res.end(reply.body);
}

/** A route's handler: the operation, served from this request. */
function route(spec) {
  return async (req, res) => {
    send(res, await serve(spec, {
      contentType: req.headers["content-type"],
      accept: req.headers.accept,
      query: queryOf(req.url),
      body: () => bytesOf(req),
    }));
  };
}
