import { init } from './wrapper.__GENERATED__';

describe('generated async string wrapper', () => {
  it.each(['resolve', 'reject'] as const)('retains the UTF-8 input until the call settles (%s)', async outcome => {
    let resolveCall!: (value: string) => void;
    let rejectCall!: (reason: Error) => void;
    const heap = new ArrayBuffer(256);
    const em = {
      HEAPU8: new Uint8Array(heap),
      HEAPU32: new Uint32Array(heap),
      _malloc: jest.fn().mockReturnValueOnce(8).mockReturnValueOnce(64),
      _free: jest.fn(),
      intArrayFromString: (value: string) => [...Buffer.from(value, 'utf8'), 0],
      ccall: jest.fn(),
      async_call: jest.fn((start: () => void) => {
        start();
        return new Promise<string>((resolve, reject) => {
          resolveCall = resolve;
          rejectCall = reject;
        });
      }),
    };
    const { Z3 } = await init(async () => em);
    const script = '(echo "λ")(check-sat)';
    const result = Z3.eval_smtlib2_string(1 as any, script);
    const bytes = [...Buffer.from(script, 'utf8'), 0];

    expect(em._malloc).toHaveBeenLastCalledWith(bytes.length);
    expect(em.ccall).toHaveBeenCalledWith('async_Z3_eval_smtlib2_string', 'void', ['number', 'number'], [1, 64]);
    expect(Array.from(em.HEAPU8.slice(64, 64 + bytes.length))).toEqual(bytes);
    expect(em._free).not.toHaveBeenCalled();

    if (outcome === 'resolve') {
      resolveCall('sat');
      await expect(result).resolves.toBe('sat');
    } else {
      rejectCall(new Error('worker failed'));
      await expect(result).rejects.toThrow('worker failed');
    }
    expect(em._free).toHaveBeenCalledTimes(1);
    expect(em._free).toHaveBeenCalledWith(64);
  });
});
