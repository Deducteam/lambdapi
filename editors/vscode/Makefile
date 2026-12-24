default: compile

compile: node_modules
	npm run compile

node_modules:
	npm install

clean:
	rm -rf node_modules out

VSCE = $(shell which vsce)
ifneq ($(VSCE),)
JQ = $(shell which jq)
ifneq ($(JQ),)
VERSION = $(shell cat package.json | jq '.version')
endif

.PHONY: vsix
vsix: compile
ifeq ($(VERSION),)
	@echo 'jq not found. Please install it with \'sudo apt-get install jq\' or do \'VERSION=X.Y.Z make vsix\' (with the same version number as in package.json)'
else
	vsce package
endif

else
vsix:
	@echo 'vsce not found. Please install it with \'npm install -g @vscode/vsce\'.
endif
