// Direct3D device bindings for the optional rewindable reference. Use the
// SDK's own method offsets and stdcall signatures. Every call still comes
// from the loaded game. The default reference uses the system device.
#define CINTERFACE
#include <windows.h>
#include <d3d9.h>
#include "x86_device.h"

static_assert(sizeof(void *)==4);
U32 width, height;

template<typename T> static U32 word(T value) {
    static_assert(sizeof(T)==4, "Non-word Direct3D argument");
    U32 out;
    memcpy(&out,&value,4);
    return out;
}
template<U32 Slot,typename Signature> struct Method;
template<U32 Slot,typename Result,typename... Args>
struct Method<Slot,Result (WINAPI *)(Args...)> {
    static Result WINAPI call(Args... args) {
        U32 words[12]={0,word(args)...};
        DeviceCall op={words,0,0};
        video(&op,Slot);
        if (op.count!=sizeof...(args)) device_error(Slot,"Direct3D stack imbalance");
        return static_cast<Result>(op.value);
    }
};

extern "C" IDirect3D9 *WINAPI memoryDisplay(UINT version) {
    U32 words[]={0,version,0,0,0,0,0,0,0};
    DeviceCall op={words,0,0};
    video(&op,0xaa35f8);
    return reinterpret_cast<IDirect3D9 *>(op.value);
}

static HRESULT WINAPI unsupported() {
    device_error(0,"Unexpected Direct3D method in the rewindable reference");
}
#define SLOT(K,T,F) (0xf1000000u+(K)*256u+offsetof(T,F)/sizeof(void *))
#define BIND(K,T,F) case SLOT(K,T,F): return U32(&Method<SLOT(K,T,F),decltype(T::F)>::call)
#define OBJECT(K,T) BIND(K,T,AddRef); BIND(K,T,Release)
#define RESOURCE(K,T) OBJECT(K,T); BIND(K,T,GetDevice)
#define DRIVER(F) BIND(1,IDirect3D9Vtbl,F)
#define DEVICE(F) BIND(2,IDirect3DDevice9Vtbl,F)
#define TEXTURE(F) BIND(3,IDirect3DTexture9Vtbl,F)
#define SURFACE(F) BIND(4,IDirect3DSurface9Vtbl,F)

U32 video_callback(U32 slot) {
    switch (slot) {
    OBJECT(1,IDirect3D9Vtbl);
    DRIVER(GetAdapterCount);
    DRIVER(GetAdapterIdentifier);
    DRIVER(GetAdapterModeCount);
    DRIVER(EnumAdapterModes);
    DRIVER(GetAdapterDisplayMode);
    DRIVER(CheckDeviceType);
    DRIVER(CheckDeviceFormat);
    DRIVER(CheckDeviceMultiSampleType);
    DRIVER(CheckDepthStencilMatch);
    DRIVER(GetDeviceCaps);
    DRIVER(CreateDevice);
    OBJECT(2,IDirect3DDevice9Vtbl);
    DEVICE(TestCooperativeLevel);
    DEVICE(GetAvailableTextureMem);
    DEVICE(GetDirect3D);
    DEVICE(GetDeviceCaps);
    DEVICE(GetDisplayMode);
    DEVICE(GetCreationParameters);
    DEVICE(Reset);
    DEVICE(Present);
    DEVICE(GetBackBuffer);
    DEVICE(CreateTexture);
    DEVICE(CreateVertexBuffer);
    DEVICE(CreateIndexBuffer);
    DEVICE(CreateRenderTarget);
    DEVICE(CreateDepthStencilSurface);
    DEVICE(GetRenderTargetData);
    DEVICE(CreateOffscreenPlainSurface);
    DEVICE(SetRenderTarget);
    DEVICE(GetRenderTarget);
    DEVICE(SetDepthStencilSurface);
    DEVICE(GetDepthStencilSurface);
    DEVICE(BeginScene);
    DEVICE(EndScene);
    DEVICE(Clear);
    DEVICE(SetViewport);
    DEVICE(GetViewport);
    DEVICE(SetRenderState);
    DEVICE(GetRenderState);
    DEVICE(BeginStateBlock);
    DEVICE(EndStateBlock);
    DEVICE(GetTexture);
    DEVICE(SetTexture);
    DEVICE(GetTextureStageState);
    DEVICE(SetTextureStageState);
    DEVICE(GetSamplerState);
    DEVICE(SetSamplerState);
    DEVICE(DrawIndexedPrimitive);
    DEVICE(SetFVF);
    DEVICE(GetFVF);
    DEVICE(CreateVertexShader);
    DEVICE(SetVertexShader);
    DEVICE(GetVertexShader);
    DEVICE(SetVertexShaderConstantF);
    DEVICE(GetVertexShaderConstantF);
    DEVICE(SetStreamSource);
    DEVICE(SetIndices);
    DEVICE(CreatePixelShader);
    DEVICE(SetPixelShader);
    DEVICE(GetPixelShader);
    DEVICE(SetPixelShaderConstantF);
    DEVICE(GetPixelShaderConstantF);
    RESOURCE(3,IDirect3DTexture9Vtbl);
    TEXTURE(SetLOD);
    TEXTURE(GetLOD);
    TEXTURE(GetLevelCount);
    TEXTURE(GetLevelDesc);
    TEXTURE(GetSurfaceLevel);
    TEXTURE(LockRect);
    TEXTURE(UnlockRect);
    RESOURCE(4,IDirect3DSurface9Vtbl);
    SURFACE(GetDesc);
    SURFACE(LockRect);
    SURFACE(UnlockRect);
    RESOURCE(5,IDirect3DVertexBuffer9Vtbl);
    BIND(5,IDirect3DVertexBuffer9Vtbl,Lock);
    BIND(5,IDirect3DVertexBuffer9Vtbl,Unlock);
    RESOURCE(6,IDirect3DIndexBuffer9Vtbl);
    BIND(6,IDirect3DIndexBuffer9Vtbl,Lock);
    BIND(6,IDirect3DIndexBuffer9Vtbl,Unlock);
    RESOURCE(7,IDirect3DPixelShader9Vtbl);
    BIND(7,IDirect3DPixelShader9Vtbl,GetFunction);
    RESOURCE(8,IDirect3DStateBlock9Vtbl);
    BIND(8,IDirect3DStateBlock9Vtbl,Capture);
    BIND(8,IDirect3DStateBlock9Vtbl,Apply);
    default: return U32(&unsupported);
    }
}
