SHELL := /bin/sh
CXX ?= c++
CXXFLAGS ?= -std=c++20 -O3 -Wall -Wextra -pedantic
PYTHON ?= python3
RUBY ?= ruby
export TMPDIR := $(CURDIR)/build

.PHONY: verify census tables abstract lean

verify: tables abstract lean
	@cat results/tables.log results/abstract.log results/lean.log

build results:
	mkdir -p $@

build/polynomials: polynomials.cpp | build
	$(CXX) $(CXXFLAGS) $< -o $@

build/roots: roots.cpp | build
	$(CXX) $(CXXFLAGS) $< -o $@

results/polynomials.tsv: build/polynomials | results
	$< > $@.new && mv $@.new $@

results/roots.tsv: build/roots | results
	$< > $@.new && mv $@.new $@

census: results/polynomials.tsv results/roots.tsv
	cmp results/polynomials.tsv results/roots.tsv
	cmp results/sextic-coefficients.tsv results/sextic-roots.tsv

tables: census
	$(PYTHON) -B tables.py
	$(RUBY) audit.rb > results/tables.log.new && mv results/tables.log.new results/tables.log

abstract: | build results
	$(PYTHON) -B audit_combinatorics.py > results/abstract.log.new && mv results/abstract.log.new results/abstract.log

lean: | build results
	$(PYTHON) -B check_lean.py > results/lean.log.new && mv results/lean.log.new results/lean.log
