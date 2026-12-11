<?php
/**
 * Builds an s9e/TextFormatter parser+renderer configured the way a stock
 * Flarum install configures it, so this project's hand-built stored-content
 * XML can be checked against the real thing instead of against a reading of
 * the source.
 *
 * Every line below mirrors a specific, checked piece of real Flarum config:
 *
 *   - Core's own setup first, as Formatter::getConfigurator() does before any
 *     extension's: automatic line breaks, then the Escaper, Autoemail and
 *     Autolink plugins, and duplicate tags replacing. (Missing until
 *     2026-10-24, which made bare URLs, backslash escapes and single line
 *     breaks look like round-trip losses that real Flarum doesn't have.)
 *   - `$config->Litedown` is the whole of flarum/markdown's extend.php.
 *   - The BBCode list is flarum/bbcode's `Configure::addTagsFromRepositories()`
 *     verbatim. flarum/bbcode is bundled *and* default-enabled -- it's in
 *     `EnableBundledExtensions::EXTENSION_WHITELIST` on 1.8.19, 2.0.0-rc.8 and
 *     2.0.1 -- which is why U/COLOR/CENTER/SIZE are legitimately
 *     available to a migration and not just Litedown's own tags.
 *   - The ispoiler template override is flarum/markdown's own.
 *   - POSTMENTION + its match regex are flarum/mentions'
 *     `ConfigureMentions`. `number`/`discussionid` are marked optional here
 *     only because the real extension fills them from a database lookup at
 *     parse time, which there's nothing to do standalone.
 *   - USERMENTION + its display-name match regex are flarum/mentions'
 *     `ConfigureMentions::configureUserMentions()` (2.0). Its render template
 *     links `{$PROFILE_URL}{@slug}`, where `slug` (and the shown display name)
 *     are added at render time from the live user record (FormatUserMentions);
 *     standalone, `slug` is just absent. The bare `@username` form is only
 *     matched when `flarum-mentions.allow_username_format` is on, so it's left out.
 *   - The Emoticons entry is what pianotell/flarum-ext-flamoji registers per
 *     custom emoji; one is enough to make `<E>` a known tag.
 *   - With $fofFormatting: fof/formatting's MediaEmbed (MediaPack, explicit
 *     `youtube`, its template moved to youtube-nocookie.com) and PipeTables,
 *     verbatim from that extension's extend.php -- the configuration the real
 *     forum runs (fmt_probe.php).
 *   - With $fofUpload: fof/upload 2.0.1's `file` template, the download widget for a non-image
 *     attachment: its BBCode (src/Templates/FileTemplate.php) and template
 *     (resources/templates/file.blade.php, which has no Blade syntax), registered with
 *     BBCodes->addCustom() as its AddPostDownloadTags extender does.
 */
require __DIR__ . '/vendor/autoload.php';

use s9e\TextFormatter\Configurator;
use s9e\TextFormatter\Configurator\Bundles\MediaPack;

function flarum_formatter(bool $fofFormatting = false, bool $fofUpload = false): array
{
    $config = new Configurator;
    $config->rootRules->enableAutoLineBreaks();
    $config->Escaper;
    $config->Autoemail;
    $config->Autolink;
    $config->tags->onDuplicate('replace');

    $config->Litedown;

    foreach (['B', 'I', 'U', 'S', 'URL', 'IMG', 'EMAIL', 'CODE', 'QUOTE',
              'LIST', 'DEL', 'COLOR', 'CENTER', 'SIZE', '*'] as $bbcode) {
        try {
            $config->BBCodes->addFromRepository($bbcode);
        } catch (\Exception $e) {
            // A name Litedown already claimed; the tag exists either way.
        }
    }
    $config->tags['ispoiler']->template =
        '<span class="spoiler"><xsl:apply-templates/></span>';

    $mention = $config->tags->add('POSTMENTION');
    $mention->attributes->add('displayname');
    $mention->attributes->add('id')->required = false;
    $mention->attributes->add('number')->required = false;
    $mention->attributes->add('discussionid')->required = false;
    $mention->template = '<a href="/d/{@discussionid}/{@number}" class="PostMention" '
        . 'data-id="{@id}"><xsl:value-of select="@displayname"/></a>';
    $config->Preg->match(
        '/\B@["“](?<displayname>((?!"#[a-z]{0,3}[0-9]+).)+)["”]#p(?<id>[0-9]+)\b/',
        'POSTMENTION'
    );

    $userMention = $config->tags->add('USERMENTION');
    $userMention->attributes->add('displayname');
    $userMention->attributes->add('id')->filterChain->append('#uint');
    $userMention->template = '<a href="/u/{@slug}" class="UserMention">@<xsl:value-of select="@displayname"/></a>';
    $config->Preg->match(
        '/\B@["“](?<displayname>((?!"#[a-z]{0,3}[0-9]+).)+)["”]#(?<id>[0-9]+)\b/',
        'USERMENTION'
    );

    $config->Emoticons->add(':example:', '<img class="emoji" src="/e.png" alt=":example:"/>');

    if ($fofFormatting) {
        (new MediaPack())->configure($config);
        $config->MediaEmbed->add('youtube');
        $youtube = $config->tags['YOUTUBE'];
        $youtube->template = str_replace('www.youtube.com', 'www.youtube-nocookie.com', $youtube->template);
        $config->PipeTables;
    }

    if ($fofUpload) {
        $config->BBCodes->addCustom(
            '[upl-file uuid={IDENTIFIER} size={SIMPLETEXT2}]{TEXT1}[/upl-file]',
            <<<'XSL'
<div class="ButtonGroup" data-fof-upload-download-uuid="{@uuid}">
    <div class="Button hasIcon Button--icon Button--primary"><i class="fas fa-download"></i></div>
    <div class="Button">
        <span class="fof-upload-download-label">{TEXT1}</span>
    </div>
    <div class="Button">
        <xsl:value-of select="@size"/>
    </div>
</div>
XSL
        );
    }

    return $config->finalize();
}
