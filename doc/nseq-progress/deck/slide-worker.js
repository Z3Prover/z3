// Classic worker bootstrap. Only the slide-authored worker name selects code, never an RPC payload.
(() => {
  "use strict";
  if (!/^[a-zA-Z0-9_-]+$/.test(self.name)) throw new Error("Invalid slide worker name");
  let handler;
  class Transfer {
    constructor(result, transferables) {
      this.result = result;
      this.transferables = transferables;
    }
  }
  self.CracktroWorker = {
    transfer: (result, transferables) => new Transfer(result, transferables),
    register(fn) {
      if (handler || typeof fn !== "function") throw new TypeError("Register exactly one slide worker function");
      handler = fn;
    },
  };
  importScripts(`./workers/${self.name}.js`);
  if (!handler) throw new Error(`workers/${self.name}.js did not call CracktroWorker.register`);

  // Message events are ordered, but async handlers also need to finish in order.
  let queue = Promise.resolve();
  self.onmessage = ({ data: { id, args } }) => {
    queue = queue.then(async () => {
      try {
        const result = await handler(...args);
        if (result instanceof Transfer) self.postMessage({ id, result: result.result }, result.transferables);
        else self.postMessage({ id, result });
      } catch (error) {
        self.postMessage({ id, error: { name: String(error?.name || "Error"), message: String(error?.message ?? error) } });
      }
    });
  };
  self.onmessageerror = () => { throw new Error("Cannot deserialize slide worker request"); };
})();
