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
    ruff format src tests && ruff check --fix src tests
  '';
  scripts.lint.exec = ''
    ruff format --check src tests && ruff check src tests
  '';
  scripts.refresh-examples = {
    description = "Re-prove the examples and rewrite src/lilproof/examples/.lilproof/";
    exec = ''
      rm -f src/lilproof/examples/.lilproof/*.lean
      lilproof check src/lilproof/examples
    '';
  };

  enterShell = ''
    echo "lilproof: $(python --version), Lean $(lean --version | sed -E 's/.*version ([^,]+),.*/\1/')"
    echo "  pytest -q | lint | fmt | refresh-examples | devenv test"
  '';

  # `devenv test`: lint, then the test suite.
  tasks."lilproof:test" = {
    exec = ''
      ruff format --check src tests
      ruff check src tests
      pytest -q
    '';
    after = [ "devenv:python:uv" ];
    before = [ "devenv:enterTest" ];
  };
}
