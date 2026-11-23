Your task is to perform research on the TAS Speedrunning of NES Super Mario Bros to beat the fabled TAS time of 4:54.032.

Treat this as a whitebox vulnerability research problem. Use source analysis to identify suspicious state transitions, then use emulator-guided fuzzing, symbolic execution and search to synthesize controller inputs that trigger them.

The full SMB 6502 disassembly `decompiled.html`, original ROM `super-mario.nes`, the HappyLee 4:54.032 TAS `happylee_4m54_032_official.fm2`, and `SMB_GameEndGlitch_ACE_TAS.bk2` has been provided for you.

Use `notes/` to keep findings and experiment results. Maintain `notes/README.md` as a index for notes and resources.

Scope your commits and write appropriate commit messages. Commit and push to origin main regularly.
