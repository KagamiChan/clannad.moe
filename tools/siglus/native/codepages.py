"""Generate the reference Windows profile's code pages with Python codecs.

This machine uses ACP 936 and thread locale 0x0409 (CP_THREAD_ACP 1252).
For each BMP code point, the best-fit entries below are the measured
WideCharToMultiByte(cp, 0, ...) results where lpUsedDefaultChar was false
and decoding that result did not reproduce the original code point.
"""

BEST_936 = """
00a2:a1e9 00a3:a1ea 00a5:a3a4 00a6:7c 00aa:61 00ad:2d 00af:a1a5 00b2:32 00b3:33 00b4:a1e4 00b5:a6cc 00b9:31
00ba:6f 00c0:a8a4 00c1:a8a2 00c8:a8a8 00c9:a8a6 00ca:a8ba 00cc:a8ac 00cd:a8aa 00d0:44 00d2:a8b0 00d3:a8ae 00d9:a8b4
00da:a8b2 00dc:a8b9 00dd:59 00de:54 00e2:61 00f0:65 00fd:79 00fe:74 0100:a8a1 0112:a8a5 011a:a8a7 012a:a8a9
014c:a8ad 016a:a8b1 01c1:a1ce 01cd:a8a3 01cf:a8ab 01d1:a8af 01d3:a8b3 01d5:a8b5 01d7:a8b6 01d9:a8b7 01db:a8b8 203e:a3fe
2218:a1e3 223c:a1ab 3192:d2bb 3193:b6fe 3194:c8fd 3195:cbc4 3196:c9cf 3197:d6d0 3198:cfc2 3199:bcd7 319a:d2d2 319b:b1fb
319c:b6a1 319d:ccec 319e:b5d8 319f:c8cb 322a:d4c2 322b:bbf0 322c:cbae 322d:c4be 322e:bdf0 322f:cdc1 3230:c8d5 3232:d3d0
3233:c9e7 3234:c3fb 3235:ccd8 3236:b2c6 3237:d7a3 3238:c0cd 3239:b4fa 323a:baf4 323b:d1a7 323c:bce0 323d:c6f3 323e:d7ca
323f:d0ad 3240:bcc0 3241:d0dd 3242:d7d4 3243:d6c1 3280:d2bb 3281:b6fe 3282:c8fd 3283:cbc4 3284:cee5 3285:c1f9 3286:c6df
3287:b0cb 3288:bec5 3289:caae 328a:d4c2 328b:bbf0 328c:cbae 328d:c4be 328e:bdf0 328f:cdc1 3290:c8d5 3291:d6ea 3292:d3d0
3293:c9e7 3294:c3fb 3295:ccd8 3296:b2c6 3297:d7a3 3298:c0cd 3299:c3d8 329a:c4d0 329b:c5ae 329c:caca 329d:d3c5 329f:d7a2
32a0:cfee 32a1:d0dd 32a2:d0b4 32a9:d2bd 32aa:d7da 32ab:d1a7 32ac:bce0 32ad:c6f3 32ae:d7ca 32af:d0ad 32b0:d2b9 f900:d84d
f901:b8fc f902:dc87 f903:d95a f904:bbac f905:b4ae f906:bee4 f907:fd94 f908:fd94 f909:c6f5 f90a:bdf0 f90b:c0ae f90c:c4ce
f90d:91d0 f90e:b05d f90f:c15f f910:cc7d f911:c2dd f912:c2e3 f913:df89 f914:98b7 f915:c2e5 f916:c0d3 f917:e7f3 f918:c2e4
f919:c0d2 f91a:f198 f91b:8179 f91c:c2d1 f91d:99da f91e:a080 f91f:cc6d f920:fb5b f921:8db9 f922:9e45 f923:cb7b f924:d268
f925:c0ad f926:c544 f927:cf9e f928:c0c8 f929:c0ca f92a:c0cb f92b:c0c7 f92d:81ed f92e:c0e4 f92f:84da f930:93ef f931:99a9
f932:a074 f933:b152 f934:c0cf f935:cc4a f936:cc94 f937:c2b7 f938:c2b6 f939:f494 f93a:fa98 f93b:c2b5 f93c:b593 f93d:be47
f93e:c78a f93f:e49b f940:c2b9 f941:d593 f942:89c5 f943:c5aa f944:bb5c f945:c340 f946:c0ce f947:c0da f948:d954 f949:c0d7
f94a:89be f94b:8cd2 f94c:98c7 f94d:9c49 f94e:c2a9 f94f:c0db f950:bf7c f951:c2aa f952:c0d5 f953:c0df f954:8443 f955:c1e8
f956:b6a0 f957:be63 f958:c1e2 f959:c1ea f95a:d778 f95b:9282 f95c:98b7 f95d:d65a f95e:b5a4 f95f:8c8e f960:c5ad f961:c2ca
f962:ae90 f963:b1b1 f964:b491 f965:b1e3 f966:8fcd f967:b2bb f968:c3da f969:94b5 f96a:cbf7 f96b:85a2 f96c:c8fb f96d:caa1
f96e:c87e f96f:d566 f970:9aa2 f971:b3bd f972:c9f2 f973:cab0 f974:c8f4 f975:c2d3 f976:c2d4 f977:c1c1 f978:83c9 f97a:c1ba
f97b:bc5a f97c:c1bc f97d:d58f f97e:c1bf f97f:84ee f980:85ce f981:c5ae f982:8f5d f983:c2c3 f984:9e56 f985:b55a f986:e982
f987:f350 f988:fb90 f989:c0e8 f98a:c1a6 f98b:95d1 f98c:9a76 f98d:de5d f98e:c4ea f98f:917a f990:91d9 f991:93d3 f992:9d69
f993:9f92 f994:ad49 f996:be9a f997:c293 f998:dd82 f999:c98f f99a:df42 f99b:e580 f99c:c1d0 f99d:c1d3 f99e:d1ca f99f:c1d2
f9a0:c1d1 f9a1:d566 f9a2:c1ae f9a3:c4ee f9a4:c4ed f9a5:9a9a f9a6:ba9f f9a7:ab43 f9a8:c1ee f9a9:e0f2 f9aa:8c8e f9ab:8e58
f9ac:c1af f9ad:c1e1 f9ae:ac93 f9af:c1e7 f9b0:f1f6 f9b1:e28f f9b2:c1e3 f9b3:ec60 f9b4:ee49 f9b5:c0fd f9b6:b659 f9b7:f5b7
f9b8:eb60 f9b9:90ba f9ba:c1cb f9bb:c1c5 f9bc:e5bc f9bd:c4f2 f9be:c1cf f9bf:98b7 f9c0:c1c7 f9c1:af9f f9c2:dea4 f9c3:df7c
f9c4:fd88 f9c5:959e f9c6:c8ee f9c7:84a2 f9c8:9683 f9c9:c1f8 f9ca:c1f7 f9cb:c1ef f9cc:c1f0 f9cd:c1f4 f9ce:c1f2 f9cf:bc7e
f9d0:ee90 f9d1:c1f9 f9d2:c2be f9d3:ea91 f9d4:8290 f9d5:8d91 f9d6:9c53 f9d7:dd86 f9d8:c2c9 f9d9:90fc f9da:c0f5 f9db:c2ca
f9dc:c2a1 f9dd:c0fb f9de:c0f4 f9df:c2c4 f9e0:d2d7 f9e1:c0ee f9e2:c0e6 f9e3:c4e0 f9e4:c0ed f9e5:c1a1 f9e6:eebe f9e8:d165
f9e9:c0ef f9ea:eb78 f9eb:c4e4 f9ec:c4e7 f9ed:c1df f9ee:9ffb f9ef:ad55 f9f0:cc41 f9f2:f75b f9f3:f7eb f9f4:c1d6 f9f5:c1dc
f9f6:c552 f9f7:c1a2 f9f8:f3d2 f9f9:c1a3 f9fa:a0ee f9fb:d6cb f9fc:d752 f9fd:cab2 f9fe:b2e8 f9ff:b4cc fa00:c7d0 fa01:b6c8
fa02:cdd8 fa03:ccc7 fa04:d5ac fa05:b6b4 fa06:b1a9 fa07:dd97 fa08:d0d0 fa09:bdb5 fa0a:d28a fa0b:c0aa fa10:8956 fa12:c7e7
fa15:8444 fa16:d869 fa17:d2e6 fa19:c9f1 fa1a:cfe9 fa1b:b8a3 fa1c:beb8 fa1d:beab fa1e:d3f0 fa22:d654 fa25:d2dd fa26:b6bc
fa2a:ef88 fa2b:ef95 fa2c:f05e fa2d:fa51
"""
BEST_1252 = """
0100:41 0101:61 0102:41 0103:61 0104:41 0105:61 0106:43 0107:63 0108:43 0109:63 010a:43 010b:63
010c:43 010d:63 010e:44 010f:64 0110:d0 0111:64 0112:45 0113:65 0114:45 0115:65 0116:45 0117:65
0118:45 0119:65 011a:45 011b:65 011c:47 011d:67 011e:47 011f:67 0120:47 0121:67 0122:47 0123:67
0124:48 0125:68 0126:48 0127:68 0128:49 0129:69 012a:49 012b:69 012c:49 012d:69 012e:49 012f:69
0130:49 0131:69 0134:4a 0135:6a 0136:4b 0137:6b 0139:4c 013a:6c 013b:4c 013c:6c 013d:4c 013e:6c
0141:4c 0142:6c 0143:4e 0144:6e 0145:4e 0146:6e 0147:4e 0148:6e 014c:4f 014d:6f 014e:4f 014f:6f
0150:4f 0151:6f 0154:52 0155:72 0156:52 0157:72 0158:52 0159:72 015a:53 015b:73 015c:53 015d:73
015e:53 015f:73 0162:54 0163:74 0164:54 0165:74 0166:54 0167:74 0168:55 0169:75 016a:55 016b:75
016c:55 016d:75 016e:55 016f:75 0170:55 0171:75 0172:55 0173:75 0174:57 0175:77 0176:59 0177:79
0179:5a 017a:7a 017b:5a 017c:7a 0180:62 0189:d0 0191:83 0197:49 019a:6c 019f:4f 01a0:4f 01a1:6f
01ab:74 01ae:54 01af:55 01b0:75 01b6:7a 01c0:7c 01c3:21 01cd:41 01ce:61 01cf:49 01d0:69 01d1:4f
01d2:6f 01d3:55 01d4:75 01d5:55 01d6:75 01d7:55 01d8:75 01d9:55 01da:75 01db:55 01dc:75 01de:41
01df:61 01e4:47 01e5:67 01e6:47 01e7:67 01e8:4b 01e9:6b 01ea:4f 01eb:6f 01ec:4f 01ed:6f 01f0:6a
0261:67 02b9:27 02ba:22 02bc:27 02c4:5e 02c8:27 02c9:af 02ca:b4 02cb:60 02cd:5f 02da:b0 0300:60
0301:b4 0302:5e 0303:7e 0304:af 0305:af 0308:a8 030a:b0 030e:22 0327:b8 0331:5f 0332:5f 037e:3b
0393:47 0398:54 03a3:53 03a6:46 03a9:4f 03b1:61 03b2:df 03b4:64 03b5:65 03bc:b5 03c0:70 03c3:73
03c4:74 03c6:66 04bb:68 0589:3a 066a:25 2000:20 2001:20 2002:20 2003:20 2004:20 2005:20 2006:20
2007:a0 2008:20 2009:20 200a:20 2010:2d 2011:2d 2012:2d 2015:2d 2017:3d 201b:27 201f:22 2024:b7
202f:a0 2032:27 2033:22 2035:60 2036:22 2044:2f 2070:b0 2074:34 2075:35 2076:36 2077:37 2078:38
207f:6e 2080:30 2081:31 2082:32 2083:33 2084:34 2085:35 2086:36 2087:37 2088:38 2089:39 20a1:a2
20a4:a3 20a7:50 2102:43 2107:45 210a:67 210b:48 210c:48 210d:48 210e:68 2110:49 2111:49 2112:4c
2113:6c 2115:4e 2118:50 2119:50 211a:51 211b:52 211c:52 211d:52 2124:5a 2128:5a 212a:4b 212b:c5
212c:42 212d:43 212e:65 212f:65 2130:45 2131:46 2133:4d 2134:6f 2205:d8 2212:2d 2213:b1 2215:2f
2216:5c 2217:2a 2218:b0 2219:b7 221a:76 221e:38 2223:7c 2229:6e 2236:3a 223c:7e 2248:98 2261:3d
2264:3d 2265:3d 226a:ab 226b:bb 22c5:b7 2302:a6 2303:5e 2310:ac 2320:28 2321:29 2329:3c 232a:3e
2500:2d 2502:a6 250c:2b 2510:2b 2514:2b 2518:2b 251c:2b 2524:a6 252c:2d 2534:2d 253c:2b 2550:2d
2551:a6 2552:2b 2553:2b 2554:2b 2555:2b 2556:2b 2557:2b 2558:2b 2559:2b 255a:2b 255b:2b 255c:2b
255d:2b 255e:a6 255f:a6 2560:a6 2561:a6 2562:a6 2563:a6 2564:2d 2565:2d 2566:2d 2567:2d 2568:2d
2569:2d 256a:2b 256b:2b 256c:2b 2580:af 2584:5f 2588:a6 258c:a6 2590:a6 2591:a6 2592:a6 2593:a6
25a0:a6 263c:a4 2758:7c 3000:20 3008:3c 3009:3e 300a:ab 300b:bb 301a:5b 301b:5d 30fb:b7 ff01:21
ff02:22 ff03:23 ff04:24 ff05:25 ff06:26 ff07:27 ff08:28 ff09:29 ff0a:2a ff0b:2b ff0c:2c ff0d:2d
ff0e:2e ff0f:2f ff10:30 ff11:31 ff12:32 ff13:33 ff14:34 ff15:35 ff16:36 ff17:37 ff18:38 ff19:39
ff1a:3a ff1b:3b ff1c:3c ff1d:3d ff1e:3e ff20:40 ff21:41 ff22:42 ff23:43 ff24:44 ff25:45 ff26:46
ff27:47 ff28:48 ff29:49 ff2a:4a ff2b:4b ff2c:4c ff2d:4d ff2e:4e ff2f:4f ff30:50 ff31:51 ff32:52
ff33:53 ff34:54 ff35:55 ff36:56 ff37:57 ff38:58 ff39:59 ff3a:5a ff3b:5b ff3c:5c ff3d:5d ff3e:5e
ff3f:5f ff40:60 ff41:61 ff42:62 ff43:63 ff44:64 ff45:65 ff46:66 ff47:67 ff48:68 ff49:69 ff4a:6a
ff4b:6b ff4c:6c ff4d:6d ff4e:6e ff4f:6f ff50:70 ff51:71 ff52:72 ff53:73 ff54:74 ff55:75 ff56:76
ff57:77 ff58:78 ff59:79 ff5a:7a ff5b:7b ff5c:7c ff5d:7d ff5e:7e
"""


def dbcs_pairs():
    # Windows assigns private characters to unused GBK positions in three
    # distinct runs. The 0x7f column is never a valid trail byte.
    extra = 0xe766
    for high in range(0x81, 0xff):
        for low in range(0x40, 0xff):
            if low == 0x7f:
                continue
            code = high * 256 + low
            try:
                value = ord(bytes([high, low]).decode("gbk"))
            except UnicodeDecodeError:
                if low >= 0xa1 and (0xaa <= high <= 0xaf or high >= 0xf8):
                    row = high - (0xaa if high <= 0xaf else 0xf8 - 6)
                    value = 0xe000 + row * 94 + low - 0xa1
                elif 0xa1 <= high <= 0xa7 and low <= 0xa0:
                    value = 0xe4c6 + (high - 0xa1) * 96 + low - 0x40 - (low > 0x7f)
                else:
                    value = extra
                    extra += 1
            yield code, value
    if extra != 0xe865:
        raise ValueError("Unexpected Python GBK mapping")


def decode_1252(n):
    try:
        return ord(bytes([n]).decode("cp1252"))
    except UnicodeDecodeError:
        return n


def codepage_tables():
    pairs = dict(dbcs_pairs())
    western = {n: decode_1252(n) for n in range(256)}
    chinese = {**{i: i for i in range(128)}, 0x80: 0x20ac, 0xff: 0xf8f5, **pairs}

    def reverse(mapping, extra):
        out = [0] * 65536
        for code, value in mapping.items():
            out[value] = code
        for item in extra.split():
            value, code = (int(x, 16) for x in item.split(":"))
            if out[value]:
                raise ValueError(f"Unexpected best-fit overlap for {value:04x}")
            out[value] = code
        return out

    def table(name, items, kind="uint16_t"):
        values = list(items)
        rows = [",".join(map(str, values[i:i+32])) for i in range(0, len(values), 32)]
        return f"const {kind} {name}[{len(values)}]={{\n" + ",\n".join(rows) + "\n};\n"

    return ("#include <stdint.h>\n"
            + table("decode_936", pairs.values())
            + table("decode_1252", western.values())
            + table("encode_936", reverse(chinese, BEST_936))
            + table("encode_1252", reverse(western, BEST_1252), "uint8_t"))
