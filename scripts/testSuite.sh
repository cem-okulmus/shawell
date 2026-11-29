#!/usr/bin/env bash
# Runs one document of the W3C SHACL test suite against GraphDB.
# Run it from the repository root, after `go build`: scripts/testSuite.sh <path under resources/W3_SHACL_Test_Suite_Core> [extra flag]


SPARQL_ENDPOINT=http://localhost:7200/repositories/graphdb
UPDATE_ENDPOINT=http://localhost:7200/repositories/graphdb/statements
# SPARQL_ENDPOINT=http://localhost:8890/sparql-auth/
# UPDATE_ENDPOINT=http://localhost:8890/sparql-auth/


time ./shawell   -endpointUpdate $UPDATE_ENDPOINT  -endpoint $SPARQL_ENDPOINT  -shaclDoc resources/W3_SHACL_Test_Suite_Core/$1 -dataIncluded $2
