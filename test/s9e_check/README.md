# Checking migrated content against the real formatter

`ipb_to_flarum.py` writes Flarum's stored post content — s9e/TextFormatter XML —
by hand, rather than calling Flarum's `Formatter` service (it has no Flarum to call).
For most of this project's life that meant content fidelity was verified by *reading*
the formatter's source and its test fixtures. This harness closes that gap: it runs
the **real s9e/TextFormatter library, configured the way a stock Flarum install
configures it**, so the script's output can be rendered, unparsed and re-parsed for
real.

Everything in `formatter.php` mirrors a specific piece of real Flarum config, and says
which — see its header comment. The one thing it can't reproduce standalone is
flarum/mentions' database lookup, so a re-parsed `POSTMENTION` comes back without
`discussionid`/`number`; that shows up as `href="/d//"` in round-trip output and is a
harness limitation, not a migration defect.

## Setup

Needs PHP 8.1+ with `dom`, `xsl`, `filter` and `mbstring`, plus Composer.

```bash
cd test/s9e_check
composer install          # vendor/ is gitignored
```

## Getting ground truth

The most useful mode. Write the formatting you care about as Markdown/BBCode and see
exactly what real Flarum would store for it — that's where every `<s>`/`<e>`/`<i>`
delimiter this script synthesizes came from:

```bash
printf 'H~2~O and 4^th^\n\n[u]under[/u] [color=red]red[/color]\n' | php check.php parse
```

```
=== XML ===
<r><p>H<SUB><s>~</s>2<e>~</e></SUB>O and 4<SUP><s>^</s>th<e>^</e></SUP></p>

<p><U><s>[u]</s>under<e>[/u]</e></U> <COLOR color="red"><s>[color=red]</s>red<e>[/color]</e></COLOR></p>
</r>
```

## Rendering this script's output

```bash
python3 - <<'PY' | php check.php render
import sys; sys.path.insert(0, '../..')
import ipb_to_flarum as M
sys.stdout.write(M.clean_and_render(open('/path/to/ips_post.html').read(), 'rich-editable'))
PY
```

## Round-tripping it (the `--content-mode rich-editable` check)

Renders the XML, unparses it back to Markdown exactly as Flarum's "edit this post"
flow does, re-parses, renders again, and diffs. Anything that differs is formatting a
user would lose by opening a migrated post in the editor and saving it unchanged.

```bash
php check.php roundtrip /tmp < post.xml
diff /tmp/rt_before.html /tmp/rt_after.html
```

Differences that are expected, not bugs:

- `<strong><em>` vs `<em><strong>` nesting order — renders identically.
- `font-size` above 36px coming back clamped to 36 — s9e's SIZE BBCode has a
  documented 8–36 range, applied at parse time. Written directly, the original size
  renders exactly; it only clamps if someone edits and saves.
- A `<sub>`/`<sup>` wrapping other markup losing its tag — Litedown's subscript syntax
  can't express that, so the script deliberately emits the tag without delimiters
  (renders right, degrades cleanly) rather than leaving stray `~` in the text.
- A custom emoji whose code contains Markdown punctuation (`<E>^o)</E>`) re-parsing as
  formatting. This harness configures one custom emoji only. (Literal punctuation in ordinary
  text is escaped by the script, as `<ESC><s>\</s>*</ESC>`, which renders a bare `*`.)
- A bare URL or a YouTube/Facebook link written as plain text becoming a link or an embed.
  That's real Flarum (Autolink, fof/formatting's MediaEmbed) improving it, not a loss.
- Two `<br>`s in a row becoming a paragraph break, and a `<br>` that ends a paragraph going:
  Markdown can't say either, and both look the same.

## Comparing with/without `fof/formatting`

`fmt_probe.php` is `check.php` plus `fof/formatting`'s MediaEmbed and PipeTables plugins, wired
exactly as that extension's own `extend.php` wires them. Diff it against `check.php render` on the
same input to see both halves of a graceful degradation — that comparison is what established the
`<YOUTUBE id="…"><URL …/></YOUTUBE>` output this script emits is right whether or not the
extension is installed:

```bash
php check.php render     < post.xml   # forum without fof/formatting -> a link
php fmt_probe.php        < post.xml   # forum with it                -> an embedded player
```

Tables are the other half of that comparison, and the reason `fmt_probe.php` also has a
`roundtrip` mode (`check.php`'s can't reach them — `<TABLE>` only exists when PipeTables is
on). Note that a table typed *natively* in Flarum degrades exactly the same way a migrated
one does, which is why the script emits real tables when the extension is present rather
than avoiding them:

```bash
printf '| a | b |\n|---|---|\n| 1 | 2 |\n' | php fmt_probe.php   # what Flarum stores natively
php check.php render < that_xml                                  # plugin off -> "ab\n12"
php fmt_probe.php roundtrip < post.xml                           # IDENTICAL / DIFFERS
```

## Sweeping a whole migrated database

```bash
python3 - <<'PY' > /tmp/sample.tsv
import pymysql, base64
c = pymysql.connect(host='127.0.0.1', port=13306, user='root', password='',
                    database='flarum_test', charset='utf8mb4')
cur = c.cursor()
cur.execute("SELECT id, content FROM posts WHERE MOD(id, 11) = 0")
for pid, content in cur.fetchall():
    print(f"{pid}\t{base64.b64encode(content.encode()).decode()}")
PY
php check.php batch < /tmp/sample.tsv
```
