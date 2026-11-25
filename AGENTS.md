Your task is to perform research on the TAS Speedrunning of NES Super Mario Bros to beat the fabled TAS time of 4:54.032.

Treat this as a whitebox vulnerability research problem. Use source analysis to identify suspicious state transitions, then use emulator-guided fuzzing, symbolic execution and search to synthesize controller inputs that trigger them.

The full SMB 6502 disassembly `decompiled.html`, original ROM `super-mario.nes`, the HappyLee 4:54.032 TAS `happylee_4m54_032_official.fm2`, and `SMB_GameEndGlitch_ACE_TAS.bk2` has been provided for you.

Use `notes/` to keep findings and experiment results. Maintain `notes/README.md` as a index for notes and resources.

Scope your commits and write appropriate commit messages. Commit and push to origin main regularly.

## Tooling

A project-scoped copy of the `lean4` agent skill (`cameronfreer/lean4-skills`, MIT) lives in
`vendor/lean4-skills/`; it is registered for this repo only via `.pi/settings.json` and requires
project trust (see `notes/00-tooling-setup.md`). For the skill's helper scripts, source the env
first in every Bash call that needs them:

```bash
source scripts/lean4-env.sh && lean4-skills-preflight
```

## Reply style

End your answer with a ## Summary section, placed last, with a line (---) above it. Bottom line only. Nothing new. Show a line only when there is new content.

- TL;DR: Always. What was done this round. One line only.
- Result: After experiment rounds. Positive/negative/mixed. Key figures. One line only.
- Next: Action items, only if I must do something. Numbered, action in **bold**
- Decide: Decisions I need to make. Question numbered, then options laid out as (a), (b), ...
- Risks: Things worth flagging
- Git: Always. Commits you have made in this step.
- S3: Things that we have archived this step.
- Acronyms: Always. Acronyms used.
