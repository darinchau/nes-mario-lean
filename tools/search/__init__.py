"""Input-search harness for SMB (NES) built on cynes.

Modules
-------
nes      cynes wrapper: deterministic boot, savestates, fast RAM access, state keys
movie    FM2 / PADS byte-stream I/O and splicing
harness  TAS replay, savestate handles, segment evaluation, metrics
trace    per-frame instrumented trace of game-state variables
slack    frame-rule (21-frame IntervalTimerControl) slack table
beam     beam search / BFS over per-frame input choices
hill     random-mutation hill climbing over TAS segment inputs
verify   end-to-end verification protocol (cynes + Lean model)

See notes/36-search-harness.md for the API, throughput and results.
"""
