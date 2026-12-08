{ pkgs, ... }:

{
  packages = [
    pkgs.elan # runs the Lean release pinned in ./lean-toolchain, installing it on first use
  ];
  # ruff and pytest come from the dev dependency group, synced into the venv.

  languages.python = {
    enable = true;
    venv.enable = true;
    uv = {
      enable = true;
      sync = {
        enable = true;
        allGroups = true;
      };
    };
  };

  scripts.fmt.exec = ''
    ruff format src tests examples && ruff check --fix src tests examples
  '';
  scripts.lint.exec = ''
    ruff format --check src tests examples && ruff check src tests examples
  '';
  scripts.refresh-examples = {
    description = "Re-prove the examples and rewrite examples/.lilproof/";
    exec = ''
      rm -f examples/.lilproof/*.lean
      for f in examples/*.py; do python "$f" > /dev/null || exit 1; done
    '';
  };

  enterShell = ''
    echo "lilproof: $(python --version), Lean $(lean --version | sed -E 's/.*version ([^,]+),.*/\1/')"
    echo "  pytest -q | lint | fmt | refresh-examples | devenv test"
  '';

  # `devenv test`: lint, then the test suite.
  tasks."lilproof:test" = {
    exec = ''
      ruff format --check src tests examples
      ruff check src tests examples
      pytest -q
    '';
    after = [ "devenv:python:uv" ];
    before = [ "devenv:enterTest" ];
  };
}
