#!/bin/sh
# Registers the sdkman JDK that .sdkmanrc names with macOS's /usr/libexec/java_home.
#
# The sibling measurement checkout's build.sh pins its JDK 21 on macOS only through Homebrew's openjdk@21 or
# java_home, never through JAVA_HOME, and refuses a GraalVM there, so an sdkman candidate is invisible to it
# until a bundle under ~/Library/Java/JavaVirtualMachines points at the candidate. This script writes that
# bundle, named after the candidate, and removes bundles it wrote for other candidates. It changes nothing
# outside that directory and is idempotent.
set -eu

cd "$(dirname "$0")/.."
[ "$(uname -s)" = Darwin ] || { echo "register-sdkman-jdk: macOS only; elsewhere export JAVA_HOME" >&2; exit 2; }

candidate="$(sed -n 's/^java=//p' .sdkmanrc)"
[ -n "$candidate" ] || { echo "register-sdkman-jdk: .sdkmanrc names no java candidate" >&2; exit 2; }
home="${SDKMAN_DIR:-$HOME/.sdkman}/candidates/java/$candidate"
[ -x "$home/bin/java" ] || { echo "register-sdkman-jdk: $candidate is not installed; run: sdk env install" >&2; exit 1; }

release_value() { sed -n "s/^$1=\"\(.*\)\"$/\1/p" "$home/release"; }
version="$(release_value JAVA_VERSION)"
vendor="$(release_value IMPLEMENTOR)"
major="${version%%.*}"

machines="$HOME/Library/Java/JavaVirtualMachines"
bundle="$machines/sdkman-java-$candidate.jdk"
for stale in "$machines"/sdkman-java-*.jdk; do
  [ -e "$stale" ] && [ "$stale" != "$bundle" ] && rm -rf "$stale"
done

mkdir -p "$bundle/Contents"
ln -sfn "$home" "$bundle/Contents/Home"
cat > "$bundle/Contents/Info.plist" <<EOF
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
	<key>CFBundleIdentifier</key>
	<string>io.sdkman.java.$candidate</string>
	<key>CFBundleName</key>
	<string>sdkman java $candidate</string>
	<key>CFBundleInfoDictionaryVersion</key>
	<string>6.0</string>
	<key>CFBundlePackageType</key>
	<string>BNDL</string>
	<key>CFBundleShortVersionString</key>
	<string>$version</string>
	<key>CFBundleVersion</key>
	<string>$version</string>
	<key>JavaVM</key>
	<dict>
		<key>JVMCapabilities</key>
		<array>
			<string>CommandLine</string>
		</array>
		<key>JVMPlatformVersion</key>
		<string>$major</string>
		<key>JVMVendor</key>
		<string>$vendor</string>
		<key>JVMVersion</key>
		<string>$version</string>
	</dict>
</dict>
</plist>
EOF

/usr/libexec/java_home -V 2>&1 | grep -F "$bundle" \
  || { echo "register-sdkman-jdk: java_home does not list $bundle" >&2; exit 1; }
