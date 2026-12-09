# lilproof-cli

The `lilproof` command for [lilproof](https://github.com/hyperprior/lilproof), which proves
properties of Python functions in Lean 4. The library has no dependencies; this package
adds the command line (typer), a guide written for coding agents, and runnable examples.

```sh
uv tool install lilproof-cli   # or: uvx lilproof-cli guide
lilproof check                 # prove every @prove claim under the current directory
lilproof check --frozen        # CI: rerun Lean on every proof, require records
lilproof guide                 # how to use lilproof
lilproof guide examples        # runnable examples by domain; `... examples NAME` prints one
```
