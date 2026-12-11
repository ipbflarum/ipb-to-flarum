<?php
/**
 * Three ways to check this project's stored-content XML against the real
 * formatter. See README.md.
 *
 *   php check.php parse                 Markdown/BBCode on stdin -> XML + HTML + unparse.
 *                                       Use this to get *ground truth* for how real
 *                                       Flarum stores a given piece of formatting.
 *   php check.php render                XML on stdin -> rendered HTML.
 *   php check.php roundtrip [outdir]    XML on stdin -> renders it, unparses it back to
 *                                       Markdown the way Flarum's edit-post flow does,
 *                                       re-parses, renders again, and reports whether the
 *                                       two HTML outputs match. Writes rt_before.html,
 *                                       rt_markdown.md and rt_after.html for diffing.
 *   php check.php batch                 One "<id>\t<base64 XML>" per line on stdin;
 *                                       renders every one and reports failures. For
 *                                       sweeping a whole migrated database.
 */
require __DIR__ . '/formatter.php';
$formatter = flarum_formatter();
$parser    = $formatter['parser'];
$renderer  = $formatter['renderer'];

$mode = $argv[1] ?? 'render';
$out  = $argv[2] ?? sys_get_temp_dir();

if ($mode === 'batch') {
    $ok = $fail = 0;
    $errors = [];
    while (($line = fgets(STDIN)) !== false) {
        $line = rtrim($line, "\n");
        if ($line === '') {
            continue;
        }
        [$id, $b64] = explode("\t", $line, 2);
        try {
            if ($renderer->render(base64_decode($b64)) === null) {
                throw new \Exception('null render');
            }
            $ok++;
        } catch (\Throwable $e) {
            $fail++;
            if (count($errors) < 20) {
                $errors[] = "post $id: " . $e->getMessage();
            }
        }
    }
    echo "rendered OK: $ok, failed: $fail\n";
    foreach ($errors as $error) {
        echo "  $error\n";
    }
    exit($fail === 0 ? 0 : 1);
}

$input = stream_get_contents(STDIN);

if ($mode === 'parse') {
    $xml = $parser->parse($input);
    echo "=== XML ===\n$xml\n";
    echo "=== HTML ===\n" . $renderer->render($xml) . "\n";
    echo "=== UNPARSE ===\n" . s9e\TextFormatter\Unparser::unparse($xml) . "\n";
    exit(0);
}

if ($mode === 'roundtrip') {
    $before   = $renderer->render($input);
    $markdown = s9e\TextFormatter\Unparser::unparse($input);
    $after    = $renderer->render($parser->parse($markdown));
    file_put_contents("$out/rt_before.html", $before);
    file_put_contents("$out/rt_markdown.md", $markdown);
    file_put_contents("$out/rt_after.html", $after);
    echo ($before === $after) ? "IDENTICAL\n" : "DIFFERS\n";
    exit($before === $after ? 0 : 1);
}

echo $renderer->render($input);
