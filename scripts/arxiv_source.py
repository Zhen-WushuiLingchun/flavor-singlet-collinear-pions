"""Deterministic comment removal for the bound manuscript's arXiv source."""

import re


_STYLE_BEGIN = r"\begin{filecontents*}{jheppub.sty}" + "\n"
_STYLE_END = r"\end{filecontents*}" + "\n"
_UPSTREAM = "https://jhep.sissa.it/jhep/help/JHEP/TeXclass/DOCS/jheppub.sty"
_UPSTREAM_R534 = (
    "https://raw.githubusercontent.com/johngarg/jhep-template/"
    "aae7117ff0483b9234c4bc0e5860b0e506c4adbd/jheppub.sty"
)
_ESCAPE_OR_COMMENT = re.compile(r"\\[^\n]|%")
_CONTROL_WORD_AT_END = re.compile(r"(?:^|[^\\])(?:\\\\)*\\[A-Za-z@]+$")


def _text(source: bytes) -> str:
    return source.decode("utf-8").replace("\r\n", "\n")


def _comment_start(line: str) -> int | None:
    for match in _ESCAPE_OR_COMMENT.finditer(line):
        if match.group() == "%":
            return match.start()
    return None


def comment_counts(source: bytes) -> dict[str, int]:
    """Count unescaped percent comments under the source's standard TeX catcodes."""
    counts = {"whole_line": 0, "inline": 0}
    for line in _text(source).splitlines():
        start = _comment_start(line)
        if start is not None:
            counts["inline" if line[:start].strip() else "whole_line"] += 1
    return counts


def _strip_comments(source: str) -> str:
    """Preserve the effect of a commented end-of-line without retaining `%`."""
    output = []
    continuation = []
    for line in source.splitlines(keepends=True):
        start = _comment_start(line)
        if start is not None:
            prefix = line[:start]
            if not prefix.strip():
                continue
            if continuation:
                prefix = prefix.lstrip(" \t")
            if _CONTROL_WORD_AT_END.search(prefix):
                prefix += " "  # Prevent fusion with the next line's leading letters.
            continuation.append(prefix)
            continue
        if not continuation:
            output.append(line)
            continue
        # TeX drops indentation at the start of the resumed line. A blank line is \par.
        continuation.append(line.lstrip(" \t") if line.strip() else "\\par\n")
        output.append("".join(continuation))
        continuation.clear()
    if continuation:
        output.append("".join(continuation) + "\n")
    return "".join(output)


def _submission_style(source: str, version: str, upstream: str, earlier_change: str) -> str:
    identity = rf"\ProvidesPackage{{jheppub}}[{version}]"
    if source.count(identity) != 1 or "Copyright 2013 SISSA Medialab" not in source:
        raise ValueError(f"Unrecognized local jheppub source for {version}")
    replacement = "\n".join((
        rf"\ProvidesPackage{{jheppub}}[{version} modified submission copy]",
        r"\PackageInfo{jheppub}{Copyright 2013 SISSA Medialab.",
        r"  \MessageBreak Released under the LaTeX Project Public License, version 1.3 or later.",
        r"  \MessageBreak License: https://www.latex-project.org/lppl/lppl-1-3c/",
        r"  \MessageBreak Upstream is author-maintained by SISSA Medialab.",
        rf"  \MessageBreak Upstream source: {upstream}",
        rf"  \MessageBreak Earlier local adaptation: {earlier_change}",
        r"  \MessageBreak This copy removes comments, preserves TeX spacing, and adds this notice.}",
    ))
    return _strip_comments(source).replace(identity, replacement, 1)


def strip_main_tex(source: bytes) -> bytes:
    """Convert the working copy or Git blob to one LF arXiv main.tex byte stream."""
    main = _text(source)
    before, begin, rest = main.partition(_STYLE_BEGIN)
    embedded, end, after = rest.partition(_STYLE_END)
    if not begin or not end or _STYLE_BEGIN in after:
        raise ValueError("Expected one embedded jheppub filecontents block")
    style = _submission_style(
        embedded, "2013/03/21 r534", _UPSTREAM_R534,
        "adds the no-natbib-sort option and moves option processing before package imports.",
    )
    return (_strip_comments(before) + begin + style + end + _strip_comments(after)).encode("utf-8")


def strip_jheppub(source: bytes) -> bytes:
    """Prepare the separately loaded 2018 jheppub style and keep its attribution."""
    return _submission_style(
        _text(source), "2018/12/04 v.1.1227", _UPSTREAM,
        "removes the legacy pagecolor option from the hyperref import.",
    ).encode("utf-8")
