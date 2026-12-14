"""Render the checked Steam diagram projections with Graphviz, without a browser."""
from collections import defaultdict
from html import escape
import json
from pathlib import Path
import subprocess
import re

from steam_diagram import diagram
from steam_catalog import references

ROOT = Path(__file__).resolve().parents[1]
FONT = "Noto Sans CJK SC"
INK, MUTED, TEAL, ORANGE, ROSE = "#192f48", "#516881", "#006b66", "#995118", "#9a3355"


def q(s):
    return json.dumps(s, ensure_ascii=False)


def line(s, size=12, color=INK, bold=False, width=31, bg="#ffffff"):
    parts = [""]
    for token in re.findall(r"\d+[分日]?|.", s):
        if len(parts[-1]) + len(token) > width and token not in "，。、？！：；）」』":
            parts.append("")
        parts[-1] += token
    text = '<BR ALIGN="LEFT"/>'.join(map(escape, parts))
    if len(parts) > 1:
        text += '<BR ALIGN="LEFT"/>'
    if bold:
        text = f'<B>{text}</B>'
    return f'<TR><TD ALIGN="LEFT" BGCOLOR="{bg}"><FONT POINT-SIZE="{size}" COLOR="{color}">{text}</FONT></TD></TR>'


def card(site, content, border="#b4c6d6"):
    return (f'{q(site)} [label=<<TABLE BORDER="1" CELLBORDER="0" CELLSPACING="0" CELLPADDING="5" '
            f'COLOR="{border}">{content}</TABLE>>];')


def draw(path, title, lines):
    dot = f'''digraph G {{
    graph [fontname="{FONT}", bgcolor="#f4f7fa", pad=.3, nodesep=.35, ranksep=.32,
           label={q(title)}, labelloc=t, labeljust=l, fontsize=19, fontcolor="{INK}", ordering=out];
    node [fontname="{FONT}", shape=plain];
    edge [fontname="{FONT}", color="#65839e", fontcolor="{MUTED}", fontsize=12, arrowsize=.75, penwidth=1.5];
    ''' + '\n'.join(lines) + '\n}'
    subprocess.run(["dot","-Tsvg","-o",path.with_suffix(".svg"),"-Tpdf","-o",path.with_suffix(".pdf")],
                   input=dot, text=True, check=True)


def render(game):
    folder = ROOT / "data/steam" / game
    dest = ROOT / "out/238-graphs" / game
    dest.mkdir(parents=True, exist_ok=True)

    def read(name):
        return json.loads((folder / f"{name}.json").read_bytes())

    graph, view = read("graph"), read("diagram")
    if view != diagram(graph):
        raise ValueError("Stale diagram")
    nodes, groups = graph["nodes"], view["groups"]
    info, notes, anchors, conditions = map(read, ("events","notes","anchors","conditions"))
    titles = {k:v["title"][0] for k,v in info["sections"].items()}
    sections = {start:[k for k in titles if any(nodes[s]["section"]==k for s in members)]
                for start,members in groups.items()}
    order = sorted(groups,key=lambda s:list(titles).index(sections[s][0]))
    names = {start:f'{i:02d}   ' + '  /  '.join(titles[k] for k in sections[start])
             for i,start in enumerate(order,1)}
    events = defaultdict(list)
    for event in info["events"].values():
        events[event["menu"]].append(event)
    exits = info["terminals"]
    effects = read("opportunities")

    def describe(test, negative=False):
        op, *args = test
        if negative and op != "picked":
            raise ValueError(test)
        if op in ("and","or"):
            sep = " 且 " if op == "and" else " 或 "
            return "（"+sep.join(map(describe,args))+"）"
        if op == "not":
            return describe(args[0], negative=True)
        if op == "score":
            return f"亚由至少 {args[0]} 分"
        if op == "clear":
            return {12001:"名雪",12002:"舞"}[args[0]] + "通关记录有效。记录不明时请保留两种走法。"
        site = args[0]
        ref = anchors[site]["date"] + "「" + notes[site]["title"][0] + "」"
        if op == "visited":
            return "见过" + ref
        if op not in ("picked","carried"):
            raise ValueError(op)
        item = anchors[site]["options"][args[1]][0]
        if negative:
            return ref + f"跳过或未选第 {args[1]+1} 项「{item}」"
        return ("继承 DREAM 的 " if op == "carried" else "") + ref + f"选 {args[1]+1}「{item}」"

    parents = defaultdict(set)
    for group in groups.values():
        for source, links in group.items():
            for ref in links:
                parents[view["hidden"].get(ref,ref)].add(source)

    def checklist(gate):
        test = nodes[gate]["test"]
        result = line(describe(test),12,INK,width=36)
        if "score" in references(test):
            earlier = set()
            todo = [gate]
            while todo:
                x = todo.pop()
                if x not in earlier:
                    earlier.add(x)
                    todo.extend(parents[x])
            result += line("亚由计分表   ·   只计实际遇到并选中的一项",12,TEAL,True,bg="#ebf8f4")
            for site in sorted(anchors, key=lambda k:(anchors[k]["date"],int(k.split("+")[1]))):
                gains = nodes[site].get("score")
                if gains and site in earlier:
                    awards = "  ".join(f"{i+1}项 {v:+}" for i,v in enumerate(gains) if v)
                    result += line(f'{anchors[site]["date"]}   {notes[site]["title"][0]}   {awards}',11,MUTED)
        return result

    def warning(site, i):
        if site not in effects:
            return ""
        result = ""
        for key, label in (("lose","此后到不了"), ("risk","视前情可能错过")):
            routes = effects[site][i][key]
            if routes:
                names = "、".join(titles[r].split(" · ")[-1] for r in routes)
                result += line(label+"   ·   "+names+"的结局",11,ORANGE,bg="#fff6e6")
        return result

    overview, pages = [], []
    for start in order:
        members = groups[start]
        overview.append(card(start,line(names[start],14,TEAL,True,bg="#e1f5ef")+
                             line(f'{len(members)} 个选择与条件',11,MUTED)))
        lines, outside = [], {}
        for site, raw in members.items():
            node = nodes[site]
            gate = "test" in node
            body = ""
            if gate:
                body = line("条件   ·   "+conditions[site][0],14,ORANGE,True,bg="#fff1d7")
                body += checklist(site)
            else:
                a,n = anchors[site],notes[site]
                body = line(a["date"]+"    "+n["title"][0],15,INK,True,bg="#e3effb")
                body += line(n["summary"][0],12,MUTED)
                for i,option in enumerate(a["options"]):
                    gain = node["score"][i] if "score" in node else 0
                    label = f'{i+1}    {option[0]}' + (f'    亚由 {gain:+}' if gain else '')
                    body += line(label,13,TEAL,True,bg="#eaf8f4")
                    body += line(n["options"][i][0])
                    body += warning(site,i)
                for event in events[site]:
                    body += line("事件   ·   "+event["title"][0]+"    "+event["hint"][0],11,ROSE,bg="#fff1f4")
            if site == start:
                intro = "".join(line(titles[k]+"    "+info["sections"][k]["summary"][0],
                                     12,TEAL,width=36,bg="#dbf4ef") for k in sections[start])
                body = intro + body
            lines.append(card(site,body,ORANGE if gate else "#a2b8ce"))
            targets = defaultdict(list)
            for i,ref in enumerate(raw):
                target = view["hidden"].get(ref,ref)
                targets[target].append(("是","否")[i] if gate else str(i+1))
            for target, labels in targets.items():
                if target not in members:
                    outside[target] = True
                color = (TEAL if labels==["是"] else ORANGE) if gate else "#527698"
                label = "  " + " · ".join(labels) + "  "
                lines.append(f'{q(site)} -> {q(target)} [label={q(label)},color="{color}",fontcolor="{color}"];')
        for target in outside:
            overview.append(f'{q(start)} -> {q(target)};')
            if target in groups:
                lines.append(card(target,line("转至   "+names[target],14,TEAL,True,bg="#dbf4ef"),TEAL))
            else:
                end = exits[target]
                recovery = []
                for source, cases in end.get("retryBySource",{}).items():
                    if source in members:
                        for case in cases:
                            hint = case["hint"][0]
                            if hint not in recovery:
                                recovery.append(hint)
                detail = "".join(line(hint,12,INK) for hint in recovery or [end["retry"][0]])
                lines.append(card(target,line(end["title"][0],14,ROSE,True,bg="#ffe9ee")+detail,ROSE))
        path = dest / (names[start][:2]+"-"+sections[start][0])
        draw(path, game+"     /     "+names[start], lines)
        pages.append(path)
    for site,end in exits.items():
        label = line(end["title"][0],13,ROSE,True,bg="#ffe9ee")
        if site in graph["entries"].values():
            label += line("独立入口 · 无选项",11,MUTED)
            label += line(info["sections"][nodes[site]["section"]]["summary"][0],11,MUTED,width=20)
        overview.append(card(site,label,ROSE))
    first = dest/"00-overview"
    legend = ("名雪通关记录影响真琴的早餐选择。舞通关记录影响佐祐理分支。" if game == "Kanon" else
              "各篇从标题分别进入。鸟篇的小路取决于继承的 DREAM 记录。")
    overview.append(card("legend",line("读图说明",14,INK,True,bg="#e3effb") +
        line("按游戏顺序从 1 开始编号。共用箭头只说明下一站相同，得分和后续事件仍看各项说明。") +
        line("橙色条件先核对前情。未遇到和不记得是两回事，记录不明时保留两支。") +
        line(legend,12,TEAL) + line("总览展示可能去向，具体能否进入取决于沿途条件。",11,MUTED)))
    draw(first,game+"     /     路线总览    ·    含结局信息",overview)
    subprocess.run(["gs","-q","-dBATCH","-dNOPAUSE","-sDEVICE=pdfwrite",
                    "-sOutputFile="+str(dest.parent/(game+".pdf")),
                    *(p.with_suffix(".pdf") for p in [first,*pages])],check=True)


if __name__ == "__main__":
    for name in ("Kanon","AIR"):
        render(name)
