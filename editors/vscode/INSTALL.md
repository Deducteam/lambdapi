Installation from the sources
-----------------------------

- install [nvm](https://github.com/nvm-sh/nvm#install--update-script)

- install [npm](https://nodejs.org/en/about/previous-releases):
```bash
nvm install 26
```

- compile the extension:
```bash
make
```

- test in VSCode without installing it:
```
code --extensionDevelopmentPath=$LAMBDAPI_DIR/editors/vscode
```

- create the vsix package:
```bash
npm install -g @vscode/vsce
make vsix
```

The Makefile `vsix` target uses `jq` to read the extension version from
`package.json`. To install `jq`, do: `sudo apt-get install
jq`. You can also create the vsix package directly with:
```bash
npm install -g @vscode/vsce
VERSION=X.Y.Z make vsix # use the version number defined in package.json
```

- use it:
```bash
code --install-extension lambdapi-$version.vsix
```

- uninstall the extension: go to extensions (Ctrl+Shift+X), chose
  lambdapi and click on uninstall.
