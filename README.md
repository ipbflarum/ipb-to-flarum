# ipb-to-flarum

Migrates an **IP.Board / Invision Community 4.x or 5.x** forum into **Flarum 2.0** (tested
with `flarum/core` 2.0.1). It's one Python 3 script. It reads IP.Board's MySQL database and
`uploads/` folder, and writes Flarum's database and `public/` folder directly, so Flarum doesn't
need to be running while it works.

## Getting it

```bash
git clone https://github.com/ipbflarum/ipb-to-flarum.git
cd ipb-to-flarum
```

The migrator is the one file `ipb_to_flarum.py`, so downloading just that works too:
https://raw.githubusercontent.com/ipbflarum/ipb-to-flarum/main/ipb_to_flarum.py. The clone adds
this README and the test tools.

## Before you start

You need:

- **Python 3**, and the libraries the script uses:

  ```bash
  pip install pymysql beautifulsoup4 lxml bcrypt Pillow
  ```

  `bcrypt` is needed only if some members have passwords from before IP.Board used bcrypt. The
  run stops and says so if it needs it. Without `Pillow`, images are copied without being
  resized or converted, and `--favicon` is skipped.
- **Access to both MySQL databases** from wherever the script runs, and a copy of IP.Board's
  `uploads/` folder.
- **A fresh Flarum 2.0 install.** Install and enable the extensions you want *before* the
  migration, because the script writes into their tables:
  - `fof/upload` for attachments. Without it, attachments are left out, with a note in each
    post where one was.
  - `fof/formatting` (recommended): the script switches on its MediaEmbed and PipeTables
    plugins, so embedded videos and media play and tables stay tables. Without it they become
    links and code blocks.
  - one extension for each optional import you want (see [What gets migrated](#what-gets-migrated)).
- **Flarum's MySQL server running on UTC.** The run stops otherwise, because dates in a
  daylight-saving changeover hour would fail or be stored wrong. Set
  `default-time-zone='+00:00'` on the server, or `TZ=UTC` for a container.

## Quick start

1. **Check everything connects.** `--test` checks both databases and prints what would be
   imported. It writes nothing.

   ```bash
   python3 ipb_to_flarum.py \
       --src-host 127.0.0.1 --src-database ips --src-user ips --src-password '…' \
       --dst-host 127.0.0.1 --dst-database flarum --dst-user flarum --dst-password '…' \
       --test
   ```

2. **Migrate.** Use the same connection options, without `--test`:

   ```bash
   python3 ipb_to_flarum.py \
       --src-host 127.0.0.1 --src-database ips --src-user ips --src-password '…' \
       --dst-host 127.0.0.1 --dst-database flarum --dst-user flarum --dst-password '…' \
       --uploads-root /var/www/ips/uploads \
       --public-path /var/www/flarum/public \
       --base-url https://forum.example.org \
       --with-recommended
   ```

   The run asks before writing anything (`--yes` skips the question). If it stops (a crash, a
   lost connection, Ctrl-C), run the same command again: it carries on where it stopped.

3. **Run the follow-up commands it prints** at the end, such as `php flarum cache:clear`.
   Flarum won't show some of the migrated content correctly until you do.

4. **Read the end-of-run report.** It names the topics, posts and members that needed a
   decision, and why. The report is also kept in the state file's `diagnostics` table.

5. **Check in Flarum.** Look over the groups' permissions in the admin panel, and read a few
   migrated discussions with formatting, attachments and quotes.

**Starting over.** Progress is recorded in the state file (`--state-file`, by default
`./ipb_flarum_import_state.sqlite3`), and it belongs to the Flarum database it was used with.
To start again from scratch, use a fresh Flarum database *and* delete the state file. The run
refuses to continue if the two don't match.

## What gets migrated

**Always:** groups; members, with their passwords and suspensions; group memberships;
forums, as tags (a category and its forums become parent and child tags); forum permissions;
topics and posts; attachments; avatars; each forum's rules, as a locked, sticky discussion at
the top of it; members' notification and messaging preferences, where Flarum has an equivalent.
Links between posts, and links to the old forum's topics, posts, forums and profiles, are
pointed at the migrated pages.

**Passwords:** bcrypt hashes, which is what IP.Board 4 and 5 use, are copied as they are, so
members log in with their old password. Any older kind of hash can't be carried across, so
those members have to reset their password.

**Optional:** turn these on one by one, or together with `--with-recommended`. `--without`
leaves some out of it, for example `--with-recommended --without view-counts,hidden-content`.
An import whose extension isn't installed is skipped, with a warning.

| Option | What it brings across | Needs |
|---|---|---|
| `--with-private-messages` | Conversations, as private discussions | `fof/byobu` |
| `--with-hidden-content` | Topics and posts a moderator hid, kept hidden but restorable (see below) | |
| `--with-reactions` | The site's reactions and who gave them | `fof/reactions` |
| `--with-polls` | Polls | `fof/polls` |
| `--with-topic-tags` | Topics' free-form tags, as secondary tags | |
| `--with-view-counts` | Topics' view counts | `michaelbelgium/flarum-discussion-views` |
| `--with-custom-emoji` | The site's emoticon images, as custom emoji | `pianotell/flarum-ext-flamoji` 2.6.1+ (enable it as `pianotell-flamoji`) |
| `--with-nicknames` | Display names exactly as they were (see below) | `flarum/nicknames`, enabled (it ships with Flarum) |
| `--with-signatures` | Signatures (see below) | `fof/signature` |
| `--with-profile-fields` | Custom profile fields and members' answers | `fof/masquerade` (3.0+ for staff-only fields) |
| `--with-cover-photos` | Profile cover photos | `ernestdefoe/backdrop` |
| `--with-ignored-users` | Members' ignore lists | `fof/ignore-users` |
| `--with-read-state` | Which topics each member has read | |
| `--with-subscriptions` | Followed topics, forums and members | topics: `flarum/subscriptions` (enabled by default); forums: `fof/follow-tags`; members: `ianm/follow-users` |
| `--with-notifications` | Recent notifications of quotes, mentions and reactions | reactions need `--with-reactions` |
| `--with-reports` | Open reports, as flags on the reported posts (see below) | `flarum/flags` (it ships with Flarum) |
| `--with-best-answers` | Best answers and solved topics; forums that allow them become Q&A tags | `fof/best-answer` |
| `--with-warnings` | Members' warnings, with the notes to the member and to moderators (see below) | `fof/moderator-warnings` |

`--with-recommended` brings signatures in as `--with-signatures=stored`: imported, with
`fof/signature` left switched off. Switching it on shows every signature, including ones
IP.Board wasn't showing, so that takes `--with-signatures` by name, or an admin enabling it
later.

Only reports still new or under review come across; closed and rejected ones are done with.
Flarum flags only posts, so an open report on a private message, a member or anything outside
the forums is listed in the end-of-run report instead. Moderators who could see IP.Board's
reports can see the flags, with or without `--with-reports`.

A warning's strikes are its IP.Board points while IP.Board still counts them: one that has
expired comes across with none, since Flarum's strikes don't expire, and Flarum allows at most 5.
Moderators who could see or give warnings in IP.Board can do the same in Flarum.

`--with-recommended` leaves out four options that you have to ask for by name:

- `--with-member-moderators` gives each member who is a moderator in their own right, rather
  than through a group, a hidden group of their own holding their moderator abilities, because
  Flarum gives permissions only to groups. Without it they lose those abilities. The run lists
  such members when it starts.
- `--with-birthdays` copies members' birthdays (needs `datlechin/flarum-birthdays`), hidden: only
  the member sees theirs. If IP.Board's birthday setting was public, adding `--public-birthdays`
  shows them to everyone, as IP.Board did. It's members' personal data.
- `--with-post-ip` copies each post's IP address, which staff with the "view IP addresses"
  permission can see. It's members' personal data.
- `--with-mail-settings` copies IP.Board's SMTP settings and switches Flarum to sending real
  email. Use it for the final migration only. On a test copy, members would get email from it.

**Archived topics** are migrated, and locked, as IP.Board allows no replies to them: their posts
are read from IP.Board's archive table. The exception is an archive IP.Board keeps on a separate
database server, which the script can't reach; the run warns, and those topics need unarchiving in
IP.Board first.

**Not migrated:** IP.Board's other applications (calendar, gallery, blogs, downloads and so
on); member titles, points, achievements and ranks; time zones; featured topics; closed
reports; audit logs; edit reasons. Nothing redirects old IP.Board addresses, such as
bookmarks and search results, to the migrated pages.

`python3 ipb_to_flarum.py --help` lists every option. Besides the imports above, these are
worth deciding before a real run:

- `--base-url` is the Flarum forum's address. Attachment addresses and the rewritten links to
  the old forum are built from it. If Flarum won't be taking over the old forum's address
  (a test site, say), also give the old one with `--ips-url`.
- `--merge-tags-by-name` reuses Flarum's pre-installed "General" tag (or any tag with a
  forum's name) instead of adding a second one. `--merge-single-forum-categories` turns a
  category that holds a single forum of the same name into one tag.
- `--topic-tag-min-count 2` imports only the topic tags used more than once. Most free-form
  tags are one-off typos or jokes, and Flarum lists every tag on its tags page.
- `--min-posts-groups` handles forums IP.Board hides from members with fewer than N posts.
  Flarum has no such rule, so by default the script makes a hidden group per threshold
  ("15+ posts") and gives those forums to it. `--test` prints the plan.

## Known limitations

Read these before relying on the script for a production migration.

**Content is converted by this script, not by Flarum.** Flarum stores each post as XML made by
its formatter (s9e/TextFormatter), which only runs inside Flarum. This script builds that XML
itself, from IP.Board's HTML. It's checked against the real s9e/TextFormatter set up the way
Flarum sets it up (see `test/s9e_check/`), but it's still a reimplementation. Read a few
migrated posts. If formatting comes out wrong for your Flarum version, `--content-mode rich`
stores it without the extra Markdown described below, and `--content-mode plain` stores the text
alone.

**Formatting Flarum has no place for.** Bold, italic, underline, strikethrough, sub- and
superscript, text colour, font size, centring, links, images, lists, quotes, spoilers, code
blocks (with their language) and line breaks are all kept. **Font family and left, right or
justified alignment are not.** Flarum's bundled BBCode extension has no tag for them, so the
text is kept without them.

<a id="editing-migrated-posts"></a>**Editing migrated posts.** By default
(`--content-mode rich-editable`) each post also records the Markdown its formatting would be
typed as, so the formatting survives when the post is edited in Flarum. Even so, four things
change when a post is edited and saved:

- a font size above 36px becomes 36px (Flarum's limit);
- sub- or superscript wrapped around other formatting loses the sub- or superscript;
- a table that Markdown can't write (one with no header row, or a line break in a cell)
  becomes text;
- a heading with a line break in it becomes an ordinary paragraph.

**Attachments that aren't images** become `fof/upload`'s download widget, showing the file's
name and size. Downloads go through `fof/upload`, which checks its download permission; the script
gives that to the groups that could download attachments on IP.Board, forum by forum. An
attachment inside bold text or a link stays a plain link to the file, because the widget can't
sit inside them.

**Embedded media.** IP.Board stores embeds as an `<iframe>`, which is removed for safety, but
the address inside it is kept. Embeds from YouTube, Vimeo, SoundCloud, Spotify, Mixcloud,
Instagram, Facebook, Twitter/X, Reddit, Flickr, Twitch, Kickstarter and Imgur become embedded
players where `fof/formatting` is installed, stored as Flarum stores a link a member pastes on
its own, so they stay players when a post is edited. Without `fof/formatting` they're links with
the video's title. Any other embed becomes a link.

**Hidden content.** By default, topics and posts a moderator hid aren't imported. Because a
Flarum discussion must have a first post, a topic whose *first* post is hidden is then left out
entirely, replies included. `--with-hidden-content` imports them, hidden in Flarum: moderators
see them and can restore them. Content still awaiting approval, or waiting to be permanently
deleted, is never imported.

**Usernames.** Flarum usernames allow only `A–Z a–z 0–9 _ -`, so other names are changed, for
example `Jane Smith` becomes `Jane_Smith`. `--with-nicknames` keeps the original name for
display.

**Reaction pictures.** `fof/reactions` shows each reaction as an emoji or an icon, not a
picture. Each reaction gets the closest emoji by its name, every one a different emoji. The
reactions' names, and who gave which, are kept. A [plug-in](#plug-ins) can give reactions their
pictures if your Flarum has an extension that shows them.

**Emoticons.** Classic IP.Board emoticons (`:lol:`, `(Y)`) are images. By default the common,
unambiguous ones become the matching standard emoji, and the rest stay as typed text.
`--with-custom-emoji` brings the site's own emoticon images across instead. Emoji members
picked from IP.Board's emoji picker are already standard emoji and are kept as they are.

**Permissions.** Flarum's permissions are simpler than IP.Board's. Unusual settings, such as
title-only visibility, get a warning rather than stopping the run. Two kinds of forum are
locked down rather than opened up, each with a warning:

- password-protected forums: only admins and the groups exempt from the password can see them;
- forums where members see only their own topics: only admins and the moderators IP.Board let
  read every topic there can see them.

Look over the permissions in Flarum after the migration. Members who are moderators in their
own right lose those abilities unless you add `--with-member-moderators` (see
[What gets migrated](#what-gets-migrated)).

**A Flarum 2.0.2 install issue (not caused by the migration).** Flarum 2.0.2 includes a
fallback for browsers without XSLT, but `php flarum install` doesn't publish it. In a browser
with XSLT turned off (some privacy-hardened Firefox builds), the forum fails to load properly,
with `XSLTProcessor is not defined` in the browser console.
Run `php flarum assets:publish` once after installing Flarum to fix it. The installer in the
Flarum 2.1 betas already publishes the fallback itself.

## Plug-ins

`--plugin FILE` (repeatable) loads a Python file that adds migration steps for a site's own Flarum
extensions, without this script having to know them. The file defines `register(api)`; the hooks
it can use, and what a plug-in must do to stay resumable, are described in the "plug-ins" section
of `ipb_to_flarum.py`. A plug-in runs with the script's own rights: load only files you trust.

## Tests

- `test/flarum_fixture_schema.sql`: a minimal but real Flarum 2.0 schema to migrate into for testing.
- `test/s9e_check/`: runs the real s9e/TextFormatter, configured as Flarum configures it, against
  migrated content (see its README).

## Credits and licence

Originally ported from the PHP importer at https://github.com/ernestdefoe/importer (the Invision
support came from its `jpgnz/flarum-importer` fork). MIT licensed: see `LICENSE`.
