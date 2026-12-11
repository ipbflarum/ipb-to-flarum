<?php
/**
 * The same formatter as check.php (formatter.php), plus fof/formatting with
 * its MediaEmbed and PipeTables plugins switched on — configured exactly as
 * that extension's own extend.php does (MediaPack bundle, explicit `youtube`,
 * YOUTUBE template rewritten to youtube-nocookie.com).
 *
 * Use it to see what a forum *with* fof/formatting renders, and diff that
 * against `check.php render` for the same input to see the degraded form a
 * forum without it gets. That comparison is what established that this
 * project's <YOUTUBE id><URL/></YOUTUBE> output is correct both ways.
 *
 *   printf 'https://www.youtube.com/watch?v=ID\n' | php fmt_probe.php   # parse
 *   php fmt_probe.php < post.xml                                        # render
 *   php fmt_probe.php roundtrip < post.xml                              # edit round trip
 *
 * Input starting with <r>/<t> is rendered as stored content; anything else
 * is parsed as Markdown first. `roundtrip` is check.php's mode of the same
 * name, under this configuration instead of the stock one -- needed for
 * tables, whose tags only exist when PipeTables is on.
 */
require __DIR__ . '/formatter.php';
['parser' => $parser, 'renderer' => $renderer] = flarum_formatter(true);
$in = stream_get_contents(STDIN);
$xml = (strpos(ltrim($in), "<r>")===0 || strpos(ltrim($in), "<t>")===0) ? $in : $parser->parse($in);
if (($argv[1] ?? '') === 'roundtrip') {
    $before   = $renderer->render($xml);
    $markdown = s9e\TextFormatter\Unparser::unparse($xml);
    $reparsed = $parser->parse($markdown);
    $after    = $renderer->render($reparsed);
    echo "=== MARKDOWN ===\n$markdown\n=== RE-PARSED XML ===\n$reparsed\n";
    echo "=== BEFORE ===\n$before\n=== AFTER ===\n$after\n";
    echo ($before === $after) ? "IDENTICAL\n" : "DIFFERS\n";
    exit($before === $after ? 0 : 1);
}
echo "=== XML ===\n$xml\n=== HTML ===\n" . $renderer->render($xml) . "\n";
