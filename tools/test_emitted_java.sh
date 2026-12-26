#!/bin/sh
# Runs the generated tests of each golden Java package under examples/emitted/java, with Maven in the image that
# tools/lang-images.env names. It stops at the first package whose tests fail.
#
# Each package is copied out of the checkout first, so that Maven's target folder is never left in one. What Maven
# downloads is kept in the Docker volume flow-m2-java.
#   tools/test_emitted_java.sh
set -e
cd "$(dirname "$0")/.."
. tools/lang-images.env
for package in examples/emitted/java/*/; do
  echo "$package"
  docker run --rm -v flow-m2-java:/root/.m2 -v "$PWD/$package":/package:ro "$JAVA_IMAGE" \
    sh -c 'cp -R /package /tmp/package && cd /tmp/package && mvn -q -B test' || exit 1
done
