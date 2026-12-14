"""Read the shared record format of the two pinned Steam archives."""
from struct import unpack_from

DIGEST = "aea74b16f0970c31fca1dbecacb1a5bf698689345342e31acf998d9c3b6f432d"
MENU, TEST, SET = 0x128, 0x113, 0x101
JUMPS = {0x0F, 0x10F}


def archive_entries(data):
    header, count, _, unit = unpack_from("<4I", data)
    start = 44 + count * 8
    if unit != 4 or not start <= header <= len(data):
        raise ValueError("Invalid PAK header")
    names = data[start:header].split(b"\0", count)
    if len(names) != count + 1 or len(set(names[:-1])) != count:
        raise ValueError("Invalid PAK directory")
    end = header
    for idx, raw in enumerate(names[:-1]):
        block, size = unpack_from("<II", data, 44 + idx * 8)
        offset = block * unit
        if offset < end or offset + size > len(data):
            raise ValueError(f"Invalid entry {idx}")
        end = offset + size
        yield raw.decode("utf-8"), data[offset:end]


def scenes(data):
    for name, chunk in archive_entries(data):
        if not name.startswith("_"):
            yield name, chunk


def target(record):
    return unpack_from("<I", record, len(record) - 4)[0]


def decode(data):
    records = {}
    pc = 0
    while pc < len(data):
        if pc + 4 > len(data):
            raise ValueError(f"Short header at {pc}")
        size, op = unpack_from("<HH", data, pc)
        end = pc + size + size % 2
        if size < 4 or end > len(data):
            raise ValueError(f"Invalid record size at {pc}")
        records[pc] = (op, data[pc:pc + size], end)
        pc = end
    for pc, (op, record, _) in records.items():
        if op in JUMPS or op == TEST:
            if len(record) < 8 or target(record) not in records:
                raise ValueError(f"Invalid jump at {pc}")
    return records


def choices(record):
    pos = 14
    labels = {}
    count = unpack_from("<H", record, len(record) - 2)[0]
    for lang in ("ja", "en", "zh"):
        size = unpack_from("<H", record, pos)[0]
        pos += 2
        end = pos + 2 * size
        if record[end:end + 2] != b"\0\0":
            raise ValueError(f"Invalid {lang} menu length")
        labels[lang] = record[pos:end].decode("utf-16le").split("$d")
        if len(labels[lang]) != count or not all(labels[lang]):
            raise ValueError(f"Invalid {lang} option count")
        pos = end + 2
    if pos + 4 != len(record):
        raise ValueError("Unexpected menu trailer")
    return labels
