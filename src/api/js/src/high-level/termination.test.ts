import { killThreads } from '../kill-threads';
import { createApi } from './high-level';

describe('termination cleanup', () => {
  it('rejects a result delivered after termination starts', async () => {
    let resolveCall!: (value: number) => void;
    const em = {
      PThread: {
        terminateAllThreads: jest.fn(),
        unusedWorkers: [],
        runningWorkers: [],
      },
    };
    const functions: Record<string, jest.Mock> = {};
    const z3 = new Proxy(functions, {
      get(target, name: string) {
        return (target[name] ??= jest.fn(() => (name === 'get_error_code' ? 0 : 1)));
      },
    });
    z3.solver_check_assumptions = jest.fn(
      () =>
        new Promise(resolve => {
          resolveCall = resolve;
        }),
    );
    const api = createApi(z3 as any, em);
    const ctx = new api.Context('test');
    const solver = new ctx.Solver();
    const result = expect(solver.check()).rejects.toThrow('Z3 threads were terminated');
    await new Promise(resolve => setImmediate(resolve));

    const killing = killThreads(em);
    resolveCall(1);
    await result;
    await killing;
  });

  it('skips finalizers and rejects queued calls without touching the terminated heap', async () => {
    const originalRegistry = globalThis.FinalizationRegistry;
    const registries: TestRegistry[] = [];
    class TestRegistry {
      callbacks: (() => void)[] = [];
      constructor(readonly cleanup: (callback: () => void) => void) {
        registries.push(this);
      }
      register(_target: object, callback: () => void) {
        this.callbacks.push(callback);
      }
      unregister() {
        return true;
      }
    }
    globalThis.FinalizationRegistry = TestRegistry as unknown as typeof FinalizationRegistry;

    try {
      let rejectCall!: (reason: Error) => void;
      const free = jest.fn();
      const em = {
        _free: free,
        PThread: {
          terminateAllThreads: jest.fn(),
          unusedWorkers: [],
          runningWorkers: [],
        },
        async_cancel: jest.fn((reason: Error) => rejectCall(reason)),
      };
      const functions: Record<string, jest.Mock> = {};
      const z3 = new Proxy(functions, {
        get(target, name: string) {
          return (target[name] ??= jest.fn(() => (name === 'get_error_code' ? 0 : 1)));
        },
      });
      z3.solver_check_assumptions = jest.fn(() =>
        new Promise((_resolve, reject) => {
          rejectCall = reject;
        }).finally(() => em._free(1)),
      );

      const api = createApi(z3 as any, em);
      const ctx = new api.Context('test');
      const solver = new ctx.Solver();
      registries[0].cleanup(registries[0].callbacks[0]);
      expect(z3.solver_dec_ref).toHaveBeenCalledTimes(1);

      const first = expect(solver.check()).rejects.toThrow('Z3 threads were terminated');
      const second = expect(solver.check()).rejects.toThrow('Z3 threads were terminated');
      await new Promise(resolve => setImmediate(resolve));
      expect(z3.solver_check_assumptions).toHaveBeenCalledTimes(1);
      registries[1].cleanup(registries[1].callbacks[0]);

      const killing = killThreads(em);
      registries[0].cleanup(registries[0].callbacks[0]);
      await killing;
      await first;
      await second;

      expect(free).not.toHaveBeenCalled();
      expect(z3.solver_dec_ref).toHaveBeenCalledTimes(1);
      expect(z3.del_context).not.toHaveBeenCalled();
      expect(z3.solver_check_assumptions).toHaveBeenCalledTimes(1);
    } finally {
      globalThis.FinalizationRegistry = originalRegistry;
    }
  });
});
