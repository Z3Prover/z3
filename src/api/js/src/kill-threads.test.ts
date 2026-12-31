import { killThreads } from './kill-threads';
import { init as initWrapper } from './low-level/wrapper.__GENERATED__';

describe('killThreads', () => {
  it('calls terminateAllThreads and resolves when workers are already gone', async () => {
    const unusedWorkers: unknown[] = [];
    const runningWorkers: unknown[] = [];
    const mockEm = {
      PThread: {
        terminateAllThreads: jest.fn(),
        get unusedWorkers() {
          return unusedWorkers;
        },
        get runningWorkers() {
          return runningWorkers;
        },
      },
    };

    await killThreads(mockEm);

    expect(mockEm.PThread.terminateAllThreads).toHaveBeenCalledTimes(1);
  });

  it('resolves once running workers are terminated', async () => {
    const runningWorkers: unknown[] = [{}];
    const mockEm = {
      PThread: {
        terminateAllThreads: jest.fn(),
        unusedWorkers: [] as unknown[],
        get runningWorkers() {
          return runningWorkers;
        },
      },
    };

    // Simulate workers being terminated after a short delay.
    setTimeout(() => {
      runningWorkers.length = 0;
    }, 150);

    await killThreads(mockEm);

    expect(mockEm.PThread.terminateAllThreads).toHaveBeenCalledTimes(1);
  });

  it('cancels a pending async call after workers terminate', async () => {
    const runningWorkers: unknown[] = [{}];
    const mockEm = {
      PThread: {
        terminateAllThreads: jest.fn(),
        unusedWorkers: [] as unknown[],
        runningWorkers,
      },
      async_cancel: jest.fn(),
    };

    setTimeout(() => {
      runningWorkers.length = 0;
    }, 50);

    const killing = killThreads(mockEm);
    await new Promise(resolve => setTimeout(resolve, 25));
    expect(mockEm.async_cancel).not.toHaveBeenCalled();

    await killing;

    expect(mockEm.async_cancel).toHaveBeenCalledTimes(1);
    expect(mockEm.async_cancel.mock.calls[0][0]).toBeInstanceOf(Error);
  });

  it('disables freeing before terminating workers and before cancelling the call', async () => {
    const free = jest.fn();
    const mockEm = {
      _free: free,
      PThread: {
        terminateAllThreads: jest.fn((): void => {
          mockEm._free(1);
        }),
        unusedWorkers: [],
        runningWorkers: [],
      },
      async_cancel: jest.fn((): void => {
        mockEm._free(2);
      }),
    };

    await killThreads(mockEm);

    expect(mockEm.async_cancel).toHaveBeenCalledTimes(1);
    expect(free).not.toHaveBeenCalled();
    mockEm._free(3);
    expect(free).not.toHaveBeenCalled();
  });

  it('leaves freeing disabled if termination times out', async () => {
    jest.useFakeTimers({ legacyFakeTimers: true } as any);
    try {
      const free = jest.fn();
      const mockEm = {
        _free: free,
        PThread: {
          terminateAllThreads: jest.fn(),
          unusedWorkers: [{}],
          runningWorkers: [],
        },
        async_cancel: jest.fn(),
      };
      const result = expect(killThreads(mockEm)).rejects.toThrow('Waiting for threads to be killed timed out');
      jest.advanceTimersByTime(5000);
      await result;
      mockEm._free(1);
      expect(free).not.toHaveBeenCalled();
      expect(mockEm.async_cancel).not.toHaveBeenCalled();
    } finally {
      jest.useRealTimers();
    }
  });

  it('does not free an abandoned generated wrapper allocation', async () => {
    let rejectCall!: (reason: Error) => void;
    const free = jest.fn();
    const em = {
      _malloc: jest.fn(() => 32),
      _free: free,
      HEAPU32: new Uint32Array(128),
      ccall: jest.fn(),
      async_call: jest
        .fn()
        .mockImplementationOnce(() => Promise.resolve(1))
        .mockImplementation(() => new Promise((_resolve, reject) => (rejectCall = reject))),
      async_cancel: jest.fn((reason: Error) => rejectCall(reason)),
      PThread: {
        terminateAllThreads: jest.fn(),
        unusedWorkers: [],
        runningWorkers: [],
      },
    };
    const { Z3 } = await initWrapper(async () => em);

    await Z3.solver_check_assumptions(1 as any, 2 as any, [3 as any]);
    expect(free).toHaveBeenCalledWith(32);
    free.mockClear();

    const pending = expect(Z3.solver_check_assumptions(1 as any, 2 as any, [3 as any])).rejects.toThrow(
      'Z3 threads were terminated',
    );
    await killThreads(em);
    await pending;
    expect(free).not.toHaveBeenCalled();
  });
});
