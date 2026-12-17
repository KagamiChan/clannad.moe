#include "host.h"
#include <ft2build.h>
#include FT_FREETYPE_H
#include FT_TRUETYPE_TABLES_H

enum { DC=1, FONT, BITMAP, CURSOR, BRUSH };
typedef struct {
    U32 kind,bitmap,font,brush;
    U32 text,background,alignment,mode,map;
    U32 pixels,width,height,bits,stride;
    U32 size,weight,charset,debug;
} Gdi;
static FT_Library library;
static FT_Face face;
static U32 font_name,stock_font,stock_bitmap,stock_brush;
static Gdi *obj(U32 p) { return address(p,sizeof(Gdi)); }
static U32 create(U32 kind) {
    U32 p=allocate(sizeof(Gdi),true);
    obj(p)->kind=kind;
    return p;
}

static void open_face(void) {
    if (face) return;
    char path[4096];
    int n=snprintf(path,sizeof path,"%s/dat/NotoSansMonoCJKsc-Regular.otf",directory);
    if (n<0 || n>=sizeof path || FT_Init_FreeType(&library) || FT_New_Face(library,path,0,&face))
        fail(0,"Could not open the original text font");
    font_name=u16("Noto Sans Mono CJK SC Regular");
    stock_font=create(FONT);
    obj(stock_font)->size=14;
    obj(stock_font)->weight=400;
    obj(stock_font)->charset=128;
    obj(stock_font)->debug=1;
    stock_bitmap=create(BITMAP);
    stock_brush=create(BRUSH);
}
static U32 make_dc(void) {
    U32 p=create(DC);
    Gdi *dc=obj(p);
    dc->font=stock_font; dc->bitmap=stock_bitmap; dc->brush=stock_brush;
    dc->mode=2; dc->map=1; dc->background=0xffffff;
    return p;
}

static U32 metric(U32 size,U32 units) {
    return (size*units+face->units_per_EM/2)/face->units_per_EM;
}
static void text_metrics(Gdi *font,U32 p) {
    TT_OS2 *os=FT_Get_Sfnt_Table(face,ft_sfnt_os2);
    U32 size=font->size;
    U32 total=metric(size,os->usWinAscent+os->usWinDescent);
    U32 descent=metric(size,os->usWinDescent);
    // D3DX's diagnostic overlay selects a separate, positive-height GDI
    // font. Its device metrics are measured on the Windows reference.
    memset(address(p,60),0,60);
    D(p)=font->debug?size:total;
    D(p+4)=font->debug?size-2:total-descent;
    D(p+8)=font->debug?2:descent;
    D(p+12)=font->debug?0:total-size;
    D(p+20)=font->debug?size/2:metric(size,os->xAvgCharWidth);
    D(p+24)=font->debug?size*2+1:metric(size,face->max_advance_width);
    D(p+28)=font->weight;
    D(p+36)=D(p+40)=96;
    W(p+44)=0x20; W(p+46)=0xffff; W(p+48)=0x3f; W(p+50)=0x20;
    B(p+55)=font->debug?39:43;
    B(p+56)=font->charset;
}
static U32 glyph(Gdi *font,U32 ch,U32 fmt,U32 gm,U32 bytes,U32 data,U32 transform) {
    U32 index=(fmt&128)?ch:FT_Get_Char_Index(face,ch);
    bool unhinted=(fmt&256)!=0;
    fmt&=~384u;
    if (fmt!=0 && fmt!=6) fail(fmt,"Unknown glyph format");
    if (D(transform)!=65536 || D(transform+12)!=65536 || Q(transform+4))
        fail(transform,"Transformed glyph");
    if (FT_Set_Pixel_Sizes(face,0,font->size) ||
        FT_Load_Glyph(face,index,unhinted?FT_LOAD_NO_HINTING:FT_LOAD_DEFAULT) ||
        FT_Render_Glyph(face->glyph,FT_RENDER_MODE_NORMAL)) fail(ch,"Glyph rasterization failed");
    FT_GlyphSlot g=face->glyph;
    FT_Bitmap *m=&g->bitmap;
    D(gm)=m->width; D(gm+4)=m->rows;
    D(gm+8)=g->bitmap_left; D(gm+12)=g->bitmap_top;
    W(gm+16)=(g->advance.x+32)>>6;
    W(gm+18)=0;
    U32 pitch=(m->width+3)&~3u;
    if (!fmt) return 0;
    U32 needed=pitch*m->rows;
    if (data && bytes) {
        if (bytes<needed) return UINT32_MAX;
        memset(address(data,bytes),0,bytes);
        for (U32 y=0;y<m->rows;y++)
            for(U32 x=0;x<m->width;x++)
                B(data+y*pitch+x)=(m->buffer[y*m->pitch+x]*64u+127)/255u;
    }
    return needed;
}
static U32 bitmap(U32 width,U32 height,U32 bits,U32 align) {
    U32 p=create(BITMAP);
    Gdi *img=obj(p);
    img->width=width; img->height=height; img->bits=bits;
    img->stride=((width*bits+align-1)/align)*(align/8);
    if ((U64)img->stride*height>capacity) fail(height,"Invalid bitmap size");
    img->pixels=allocate(img->stride*height,true);
    return p;
}
void gdi(Abi *r,U32 va) {
    U32 a=ARG(1),b=ARG(2),c=ARG(3),d=ARG(4);
    open_face();
    switch (va) {
        case API_GetDC:
        case API_CreateCompatibleDC: OUT(make_dc(),1);
        case API_ReleaseDC: release(b); OUT(1,2);
        case API_DeleteDC: release(a); OUT(1,1);
        case API_GetStockObject:
            if (a<6) OUT(stock_brush,1);
            OUT(stock_font,1);
        case API_GetDeviceCaps:
            if (b==88 || b==90) OUT(96,2);
            if (b==12) OUT(32,2);
            if (b==14) OUT(1,2);
            fail(b,"Unsupported device capability");
        case API_SetMapMode: { U32 old=obj(a)->map; obj(a)->map=b; OUT(old,2); }
        case API_SetTextAlign: { U32 old=obj(a)->alignment; obj(a)->alignment=b; OUT(old,2); }
        case API_SetBkMode: { U32 old=obj(a)->mode; obj(a)->mode=b; OUT(old,2); }
        case API_SetBkColor: { U32 old=obj(a)->background; obj(a)->background=b; OUT(old,2); }
        case API_SetTextColor: { U32 old=obj(a)->text; obj(a)->text=b; OUT(old,2); }
        case API_CreateFontW: {
            U32 p=create(FONT);
            Gdi *font=obj(p);
            font->debug=(I32)a>=0;
            font->size=a?abs((I32)a):obj(stock_font)->size;
            font->weight=ARG(5)?ARG(5):400;
            font->charset=ARG(9);
            OUT(p,14);
        }
        case API_CreateFontIndirectW: {
            U32 p=create(FONT);
            Gdi *font=obj(p);
            font->debug=(I32)D(a)>0;
            font->size=abs((I32)D(a));
            font->weight=D(a+16)?D(a+16):400;
            font->charset=B(a+23);
            OUT(p,1);
        }
        case API_SelectObject: {
            Gdi *dc=obj(a);
            U32 kind=obj(b)->kind;
            if (kind!=FONT && kind!=BITMAP && kind!=BRUSH) fail(b,"Not a selectable object");
            U32 *slot=kind==FONT?&dc->font:kind==BITMAP?&dc->bitmap:&dc->brush;
            U32 old=*slot;
            *slot=b;
            OUT(old,2);
        }
        case API_GetFontLanguageInfo: OUT(0,1);
        case API_GetTextMetricsW:
            text_metrics(obj(obj(a)->font),b); OUT(1,2);
        case API_GetGlyphOutlineW:
            OUT(glyph(obj(obj(a)->font),b,c,d,ARG(5),ARG(6),ARG(7)),7);
        case API_GetCharacterPlacementW: {
            Gdi *font=obj(obj(a)->font);
            U32 result=ARG(5);
            if (!result || ARG(6) || c>D(result+28)) fail(va,"Unsupported shaping flags");
            if (FT_Set_Pixel_Sizes(face,0,font->size)) fail(va,"Bad font size");
            U32 x=0;
            for (U32 i=0;i<c;++i) {
                U32 ch=W(b+2*i),id=FT_Get_Char_Index(face,ch);
                if (FT_Load_Glyph(face,id,FT_LOAD_DEFAULT)) fail(va,"Bad glyph");
                U32 advance=(face->glyph->advance.x+32)>>6;
                if (D(result+4)) W(D(result+4)+2*i)=ch;
                if (D(result+8)) D(D(result+8)+4*i)=i;
                if (D(result+12)) D(D(result+12)+4*i)=advance;
                if (D(result+16)) D(D(result+16)+4*i)=x;
                if (D(result+24)) W(D(result+24)+2*i)=id;
                x+=advance;
            }
            D(result+28)=c;
            D(result+32)=c;
            OUT(x|((font->debug?font->size:metric(font->size,face->height))<<16),6);
        }
        case API_GetTextExtentPoint32W: {
            Gdi *font=obj(obj(a)->font);
            if (FT_Set_Pixel_Sizes(face,0,font->size)) fail(va,"Bad font size");
            U32 x=0;
            for (U32 i=0;i<c;++i) {
                if (FT_Load_Char(face,W(b+2*i),FT_LOAD_DEFAULT)) fail(va,"Cannot measure text");
                x+=(face->glyph->advance.x+32)>>6;
            }
            D(d)=x;
            D(d+4)=font->debug?font->size:metric(font->size,face->height);
            OUT(1,4);
        }
        case API_CreateDIBSection: {
            if (c || ARG(5) || ARG(6)) fail(va,"Unexpected DIB section");
            U32 p=bitmap(D(b+4),abs((I32)D(b+8)),W(b+14),32);
            D(d)=obj(p)->pixels;
            OUT(p,6);
        }
        case API_CreateBitmap: {
            U32 p=bitmap(a,b,c*d,16);
            U32 bytes=obj(p)->stride*b;
            if (ARG(5)) memcpy(storage+obj(p)->pixels,address(ARG(5),bytes),bytes);
            OUT(p,5);
        }
        case API_CreateIconIndirect: {
            U32 p=create(CURSOR);
            obj(p)->width=D(a+4); obj(p)->height=D(a+8);
            OUT(p,1);
        }
        case API_DestroyIcon: release(a); OUT(1,1);
        case API_DeleteObject:
            if (!a || a==stock_font || a==stock_bitmap || a==stock_brush) OUT(0,1);
            release(obj(a)->pixels);
            release(a);
            OUT(1,1);
        case API_GdiFlush: OUT(1,0);
        case API_EnumFontFamiliesExW: {
            U32 log=allocate(360,true),tm=allocate(128,true);
            memcpy(storage+log+28,storage+font_name,2*(length16(font_name)+1));
            B(log+23)=128; B(log+27)=0x21;
            D(log+16)=400;
            text_metrics(obj(stock_font),tm);
            U32 result=CALL(r,c,0,log,tm,4,d);
            release(log); release(tm);
            OUT(result,5);
        }
        default: fail(va,"Unknown GDI method");
    }
}

void checkpoint_gdi(Checkpoint *p) {
    // The immutable face is loaded during startup. Each glyph call sets
    // its own size and loads fresh metrics before reading the glyph slot.
    if (!face || !stock_font) fail(0,"Cannot checkpoint before font initialization");
    PRESERVE(p,font_name);
    PRESERVE(p,stock_font);
    PRESERVE(p,stock_bitmap);
    PRESERVE(p,stock_brush);
}
