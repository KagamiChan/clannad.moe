#pragma once

#include <dsound.h>

// The EXE owns decompression, stream refill, fades, volume, and end-of-stream
// decisions. This device only supplies PCM storage and a sample clock.
class SilentBuffer final : public IDirectSoundBuffer, public OwnedSound {
    ULONG refs = 1;
    WAVEFORMATEX format = {};
    PcmStorage samples;
    DWORD start = 0, offset = 0, frequency = 0, status = 0;
    LONG volume = 0, pan = 0;
    bool primary;
    DWORD clockPosition() {
        if (!(status & DSBSTATUS_PLAYING)) return offset;
        const auto elapsed = std::uint64_t(gameTime() - start);
        auto position = offset + elapsed * frequency / 1000 * format.nBlockAlign;
        if (position >= samples.size() && !(status & DSBSTATUS_LOOPING)) {
            status = offset = 0;
            return 0;
        }
        return DWORD(position % samples.size());
    }
public:
    explicit SilentBuffer(const DSBUFFERDESC &desc)
        : samples(desc.dwBufferBytes), primary((desc.dwFlags & DSBCAPS_PRIMARYBUFFER) != 0) {
        if (desc.lpwfxFormat) {
            format = *desc.lpwfxFormat;
            frequency = format.nSamplesPerSec;
        }
    }

    HRESULT WINAPI QueryInterface(REFIID, void **out) override { *out = nullptr; return E_NOINTERFACE; }
    ULONG WINAPI AddRef() override { return ++refs; }
    ULONG WINAPI Release() override {
        ULONG left = --refs;
        if (!left) delete this;
        return left;
    }
    HRESULT WINAPI GetCaps(DSBCAPS*) override { return E_NOTIMPL; }
    HRESULT WINAPI GetCurrentPosition(DWORD *play, DWORD *write) override {
        if (write) return E_NOTIMPL;
        if (play) *play = clockPosition();
        return DS_OK;
    }
    HRESULT WINAPI GetFormat(WAVEFORMATEX *dst, DWORD size, DWORD *used) override {
        if (used) *used = sizeof format;
        if (dst && size < sizeof format) return DSERR_INVALIDPARAM;
        if (dst) *dst = format;
        return DS_OK;
    }
    HRESULT WINAPI GetVolume(LONG *value) override { *value = volume; return DS_OK; }
    HRESULT WINAPI GetPan(LONG *value) override { *value = pan; return DS_OK; }
    HRESULT WINAPI GetFrequency(DWORD *value) override { *value = frequency; return DS_OK; }
    HRESULT WINAPI GetStatus(DWORD *value) override {
        clockPosition();
        *value = status;
        return DS_OK;
    }
    HRESULT WINAPI Initialize(IDirectSound*, const DSBUFFERDESC*) override { return DSERR_ALREADYINITIALIZED; }
    HRESULT WINAPI Lock(DWORD pos, DWORD length, void **first, DWORD *len1,
                        void **second, DWORD *len2, DWORD flags) override {
        if (flags) return E_NOTIMPL;
        if (pos >= samples.size() || length > samples.size()) return DSERR_INVALIDPARAM;
        *first = samples.data() + pos;
        DWORD room = DWORD(samples.size()) - pos;
        *len1 = room < length ? room : length;
        if (second) *second = length > room ? samples.data() : nullptr;
        if (len2) *len2 = length - *len1;
        return DS_OK;
    }
    HRESULT WINAPI Play(DWORD, DWORD, DWORD flags) override {
        if (!frequency || !format.nBlockAlign || samples.empty()) return DSERR_INVALIDCALL;
        if (!(status & DSBSTATUS_PLAYING)) start = gameTime();
        status = DSBSTATUS_PLAYING | ((flags & DSBPLAY_LOOPING) ? DSBSTATUS_LOOPING : 0);
        return DS_OK;
    }
    HRESULT WINAPI SetCurrentPosition(DWORD pos) override {
        if (pos >= samples.size()) return DSERR_INVALIDPARAM;
        offset = pos;
        start = gameTime();
        return DS_OK;
    }
    HRESULT WINAPI SetFormat(const WAVEFORMATEX *src) override {
        if (!primary) return DSERR_INVALIDCALL;
        format = *src;
        frequency = src->nSamplesPerSec;
        return DS_OK;
    }
    HRESULT WINAPI SetVolume(LONG v) override { volume = v; return DS_OK; }
    HRESULT WINAPI SetPan(LONG v) override { pan = v; return DS_OK; }
    HRESULT WINAPI SetFrequency(DWORD v) override {
        offset = clockPosition();
        start = gameTime();
        frequency = v ? v : format.nSamplesPerSec;
        return DS_OK;
    }
    HRESULT WINAPI Stop() override { offset = clockPosition(); status = 0; return DS_OK; }
    HRESULT WINAPI Unlock(void*, DWORD, void*, DWORD) override { return DS_OK; }
    HRESULT WINAPI Restore() override { return DS_OK; }
};

class SilentDevice final : public IDirectSound, public OwnedSound {
    ULONG refs = 1;
    HWND window = nullptr;
    DWORD level = DSSCL_NORMAL;
public:
    HRESULT WINAPI QueryInterface(REFIID, void **out) override { *out = nullptr; return E_NOINTERFACE; }
    ULONG WINAPI AddRef() override { return ++refs; }
    ULONG WINAPI Release() override {
        ULONG left = --refs;
        if (!left) delete this;
        return left;
    }
    HRESULT WINAPI CreateSoundBuffer(const DSBUFFERDESC *desc, IDirectSoundBuffer **out, IUnknown *outer) override {
        if (outer || !desc || !out) return DSERR_INVALIDPARAM;
        if (!(desc->dwFlags & DSBCAPS_PRIMARYBUFFER) && (!desc->lpwfxFormat ||
                desc->lpwfxFormat->wFormatTag != WAVE_FORMAT_PCM || !desc->dwBufferBytes))
            return DSERR_BADFORMAT;
        *out = new SilentBuffer(*desc);
        return DS_OK;
    }
    HRESULT WINAPI GetCaps(DSCAPS*) override { return E_NOTIMPL; }
    HRESULT WINAPI DuplicateSoundBuffer(IDirectSoundBuffer*, IDirectSoundBuffer**) override { return E_NOTIMPL; }
    HRESULT WINAPI SetCooperativeLevel(HWND w, DWORD l) override {
        window = w;
        level = l;
        return DS_OK;
    }
    HRESULT WINAPI Compact() override { return E_NOTIMPL; }
    HRESULT WINAPI GetSpeakerConfig(DWORD*) override { return E_NOTIMPL; }
    HRESULT WINAPI SetSpeakerConfig(DWORD) override { return E_NOTIMPL; }
    HRESULT WINAPI Initialize(const GUID*) override { return DSERR_ALREADYINITIALIZED; }
};

static HRESULT WINAPI createSound(const GUID *device, IDirectSound **out, IUnknown *outer) {
    if (device || outer || !out) return DSERR_INVALIDPARAM;
    *out = new SilentDevice();
    return DS_OK;
}
