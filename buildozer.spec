[app]
title = simple-cam-viewerV6
package.name = simplecamviewerv6
package.domain = org.camviewer
source.dir = .
source.include_exts = py,png,jpg,kv,atlas,wsdl,xsd
version = 6.0
requirements = hostpython3==3.11.8,python3==3.11.8,kivy==2.3.1,opencv,numpy==v1.26.4,pyjnius,audiostream,requests,urllib3,certifi,charset-normalizer,idna
orientation = all
fullscreen = 0

android.permissions = INTERNET,ACCESS_NETWORK_STATE,ACCESS_WIFI_STATE,RECORD_AUDIO,MODIFY_AUDIO_SETTINGS,WRITE_EXTERNAL_STORAGE,READ_EXTERNAL_STORAGE
android.uses_cleartext_traffic = True
android.enable_androidx = True
android.add_src = java
android.gradle_dependencies = androidx.media3:media3-exoplayer:1.4.1,androidx.media3:media3-exoplayer-rtsp:1.4.1
android.api = 34
android.minapi = 24
android.ndk = 26b
android.accept_sdk_license = True
android.archs = arm64-v8a
p4a.branch = develop

[buildozer]
log_level = 2
warn_on_root = 1
