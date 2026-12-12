-- Minimal-but-real Flarum core (+ tags/fof-upload/fof-reactions/fof-polls/
-- fof-masquerade/fof-signature/fof-byobu/fof-ignore-users) schema, for smoke-testing ipb_to_flarum.py
-- against a fresh-install-shaped target without needing a real Flarum app
-- booted anywhere. Column set mirrors what ipb_to_flarum.py actually reads/
-- writes (see _TARGET_REQUIRED_COLUMNS and the dst_*/migrate_* functions).
--
-- Usage: mysql -h127.0.0.1 -P<port> -uroot <database> < flarum_fixture_schema.sql

SET NAMES utf8mb4;
SET FOREIGN_KEY_CHECKS = 0;

-- No `position` column: real Flarum core didn't have one until a very
-- recent migration (add_position_to_groups_table) that most real installs
-- won't have yet -- found the hard way against a real fresh install, see
-- agents/flarum-target.md. Matching that common case here so this fixture actually
-- exercises ipb_to_flarum.py's column_exists()-gated fallback path.
CREATE TABLE `groups` (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  name_singular VARCHAR(100) NOT NULL,
  name_plural VARCHAR(100) NOT NULL,
  color VARCHAR(20) DEFAULT NULL,
  icon VARCHAR(100) DEFAULT NULL,
  is_hidden TINYINT(1) NOT NULL DEFAULT 0
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

INSERT INTO `groups` (id, name_singular, name_plural, color, icon, is_hidden) VALUES
  (1, 'Admin', 'Admins', '#B72A2A', 'fas fa-wrench', 0),
  (2, 'Guest', 'Guests', NULL, NULL, 0),
  (3, 'Member', 'Members', NULL, NULL, 0),
  (4, 'Mod', 'Mods', '#80349E', 'fas fa-bolt', 0);   -- seeded by every real install too

CREATE TABLE users (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  username VARCHAR(100) NOT NULL,
  email VARCHAR(150) NOT NULL,
  is_email_confirmed TINYINT(1) NOT NULL DEFAULT 0,
  password VARCHAR(100) NOT NULL,
  avatar_url VARCHAR(100) DEFAULT NULL,
  has_avatar_2x TINYINT(1) NOT NULL DEFAULT 0,
  has_avatar_3x TINYINT(1) NOT NULL DEFAULT 0,
  signature TEXT DEFAULT NULL,
  joined_at DATETIME DEFAULT NULL,
  last_seen_at DATETIME DEFAULT NULL,
  discussion_count INT NOT NULL DEFAULT 0,
  comment_count INT NOT NULL DEFAULT 0,
  suspended_until DATETIME DEFAULT NULL,
  -- flarum/nicknames (a bundled first-party extension, not core): its
  -- 2020_11_23_000000_add_nickname_column migration, made nullable in
  -- 2021_11_16. Present here so --with-nicknames is actually exercised.
  nickname VARCHAR(150) DEFAULT NULL,
  -- core: JSON since 2024_05_05_000001_convert_preferences_to_json_in_users.
  preferences JSON DEFAULT NULL,
  -- fof/byobu: 2019_07_08_000000_add_blocks_pd_to_users.
  blocks_byobu_pd TINYINT(1) NOT NULL DEFAULT 0,
  -- ernestdefoe/backdrop: 2026_10_14_000000_add_backdrop_columns_to_users, ..._000004_add_backdrop_fof_upload_columns.
  backdrop_cover VARCHAR(1024) DEFAULT NULL,
  backdrop_x DOUBLE NOT NULL DEFAULT 50,
  backdrop_y DOUBLE NOT NULL DEFAULT 50,
  backdrop_zoom DOUBLE NOT NULL DEFAULT 1,
  backdrop_small VARCHAR(1024) DEFAULT NULL,
  backdrop_file_id INT UNSIGNED DEFAULT NULL,
  UNIQUE KEY users_username_unique (username),
  UNIQUE KEY users_email_unique (email)
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

CREATE TABLE group_user (
  user_id INT UNSIGNED NOT NULL,
  group_id INT UNSIGNED NOT NULL,
  PRIMARY KEY (user_id, group_id)
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

CREATE TABLE group_permission (
  group_id INT UNSIGNED NOT NULL,
  permission VARCHAR(150) NOT NULL,
  PRIMARY KEY (group_id, permission)
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

CREATE TABLE tags (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  name VARCHAR(100) NOT NULL,
  description VARCHAR(700) DEFAULT NULL,
  slug VARCHAR(100) NOT NULL,
  color VARCHAR(20) DEFAULT NULL,
  background_path VARCHAR(255) DEFAULT NULL,
  background_mode VARCHAR(20) DEFAULT NULL,
  position INT DEFAULT NULL,
  parent_id INT UNSIGNED DEFAULT NULL,
  default_sort VARCHAR(20) DEFAULT NULL,
  is_child TINYINT(1) NOT NULL DEFAULT 0,
  discussion_count INT NOT NULL DEFAULT 0,
  is_hidden TINYINT(1) NOT NULL DEFAULT 0,
  last_posted_at DATETIME DEFAULT NULL,
  last_posted_discussion_id INT UNSIGNED DEFAULT NULL,
  last_posted_user_id INT UNSIGNED DEFAULT NULL,
  is_restricted TINYINT(1) NOT NULL DEFAULT 0,
  is_primary TINYINT(1) NOT NULL DEFAULT 0,
  post_count INT UNSIGNED NOT NULL DEFAULT 0,
  UNIQUE KEY tags_slug_unique (slug)
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

CREATE TABLE discussions (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  title VARCHAR(200) NOT NULL,
  slug VARCHAR(200) DEFAULT NULL,
  created_at DATETIME NOT NULL,
  user_id INT UNSIGNED DEFAULT NULL,
  first_post_id INT UNSIGNED DEFAULT NULL,
  comment_count INT NOT NULL DEFAULT 0,
  participant_count INT NOT NULL DEFAULT 0,
  last_post_id INT UNSIGNED DEFAULT NULL,
  last_posted_at DATETIME DEFAULT NULL,
  last_posted_user_id INT UNSIGNED DEFAULT NULL,
  last_post_number INT DEFAULT NULL,
  is_private TINYINT(1) NOT NULL DEFAULT 0,
  is_approved TINYINT(1) NOT NULL DEFAULT 1,
  is_sticky TINYINT(1) NOT NULL DEFAULT 0,
  is_locked TINYINT(1) NOT NULL DEFAULT 0,
  -- Core since 2015_09_20_224327_add_hide_to_discussions (renamed from
  -- hide_time/hide_user_id in 2018) -- what --with-hidden-content writes.
  hidden_at DATETIME DEFAULT NULL,
  hidden_user_id INT UNSIGNED DEFAULT NULL,
  -- michaelbelgium/flarum-discussion-views: 2017_11_07_223624_discussions_add_views (+ the 2018
  -- rename) -- what --with-view-counts writes.
  view_count INT NOT NULL DEFAULT 0
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

CREATE TABLE discussion_tag (
  discussion_id INT UNSIGNED NOT NULL,
  tag_id INT UNSIGNED NOT NULL,
  PRIMARY KEY (discussion_id, tag_id)
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

-- Real 1.8.19 schema (checked directly against flarum-framework's
-- framework/core/migrations/install.dump, pinned to the v1.8.19 tag): no
-- `subscription` column at this version -- that's handled elsewhere.
CREATE TABLE discussion_user (
  user_id INT UNSIGNED NOT NULL,
  discussion_id INT UNSIGNED NOT NULL,
  last_read_at DATETIME DEFAULT NULL,
  last_read_post_number INT UNSIGNED DEFAULT NULL,
  -- flarum/subscriptions (bundled, default-enabled) adds this in its own
  -- 2015 migration; --with-subscriptions writes 'follow' into it.
  subscription ENUM('follow','ignore') DEFAULT NULL,
  PRIMARY KEY (user_id, discussion_id)
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

CREATE TABLE posts (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  discussion_id INT UNSIGNED NOT NULL,
  number INT UNSIGNED NOT NULL,
  created_at DATETIME NOT NULL,
  user_id INT UNSIGNED DEFAULT NULL,
  type VARCHAR(100) NOT NULL DEFAULT 'comment',
  content LONGTEXT DEFAULT NULL,
  is_private TINYINT(1) NOT NULL DEFAULT 0,
  is_approved TINYINT(1) NOT NULL DEFAULT 1,
  ip_address VARCHAR(45) DEFAULT NULL,
  edited_at DATETIME DEFAULT NULL,
  edited_user_id INT UNSIGNED DEFAULT NULL,
  hidden_at DATETIME DEFAULT NULL,
  hidden_user_id INT UNSIGNED DEFAULT NULL,
  UNIQUE KEY posts_discussion_number_unique (discussion_id, number)
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

-- flarum-mentions (bundled core, not a third-party extension) -- checked
-- directly against its real migrations: created as mentions_posts with
-- (post_id, mentions_id) in 2015, renamed to post_mentions_post with
-- mentions_post_id in 2018, created_at added in 2022.
CREATE TABLE post_mentions_post (
  post_id INT UNSIGNED NOT NULL,
  mentions_post_id INT UNSIGNED NOT NULL,
  created_at TIMESTAMP NULL DEFAULT NULL,
  PRIMARY KEY (post_id, mentions_post_id)
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

-- flarum/mentions' user mentions: created 2015 as mentions_users (post_id, mentions_id), renamed
-- 2018 to post_mentions_user / mentions_user_id, created_at added 2022.
-- Core's notifications, as its migrations leave it in 2.0: created 2015, sender_id renamed
-- from_user_id and subject_type dropped 2018, is_read replaced by read_at, data JSON since 2024.
CREATE TABLE notifications (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  user_id INT UNSIGNED NOT NULL,
  from_user_id INT UNSIGNED DEFAULT NULL,
  type VARCHAR(100) NOT NULL,
  subject_id INT UNSIGNED DEFAULT NULL,
  data JSON DEFAULT NULL,
  created_at DATETIME NOT NULL,
  is_deleted TINYINT(1) NOT NULL DEFAULT 0,
  read_at DATETIME DEFAULT NULL
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

CREATE TABLE post_mentions_user (
  post_id INT UNSIGNED NOT NULL,
  mentions_user_id INT UNSIGNED NOT NULL,
  created_at TIMESTAMP NULL DEFAULT NULL,
  PRIMARY KEY (post_id, mentions_user_id)
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

-- fof/byobu (private messages) -- checked directly against its real source
-- (FriendsOfFlarum/byobu, tag 1.4.7): a private discussion is a completely
-- ordinary discussions/posts row (is_private=1); visibility is governed
-- solely by having a `recipients` row with removed_at IS NULL, confirmed
-- directly from Access/RecipientsConstraint.php's actual query.
CREATE TABLE recipients (
  id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  discussion_id INT UNSIGNED DEFAULT NULL,
  user_id INT UNSIGNED NOT NULL,
  group_id INT UNSIGNED DEFAULT NULL,
  created_at TIMESTAMP NULL DEFAULT NULL,
  updated_at TIMESTAMP NULL DEFAULT NULL,
  removed_at TIMESTAMP NULL DEFAULT NULL
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

CREATE TABLE settings (
  `key` VARCHAR(255) NOT NULL PRIMARY KEY,
  value TEXT DEFAULT NULL
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

-- Flarum's enabled-extension list is a JSON array in this table, not a table
-- of its own -- which is how flarum_extension_enabled() detects fof/formatting.
-- Left unseeded so a default fixture run takes the *absent* path (tables ->
-- a <CODE> block, embeds -> plain links). To exercise the other side, which is
-- what a real recreate.sh target looks like, seed it before the run:
--
--   INSERT INTO settings (`key`, value)
--     VALUES ('extensions_enabled', '["flarum-tags","fof-formatting"]');
--
-- The migration then switches fof-formatting.plugin.mediaembed/pipetables on
-- itself and emits real <TABLE> markup.

-- fof/upload (attachments)
-- No thumbnail_* columns: a newer addition to fof/upload's schema than a
-- real install actually had (found the hard way: "Unknown column
-- 'thumbnail_url' in 'INSERT INTO'" against a real target -- see
-- agents/flarum-target.md). Matching that common case here so this fixture actually
-- exercises ipb_to_flarum.py's column_exists()-gated fallback path.
CREATE TABLE fof_upload_files (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  actor_id INT UNSIGNED DEFAULT NULL,
  base_name VARCHAR(255) DEFAULT NULL,
  path VARCHAR(255) DEFAULT NULL,
  url VARCHAR(255) DEFAULT NULL,
  type VARCHAR(255) DEFAULT NULL,
  size INT UNSIGNED DEFAULT NULL,
  upload_method VARCHAR(100) DEFAULT NULL,
  created_at DATETIME DEFAULT NULL,
  remote_id VARCHAR(255) DEFAULT NULL,
  uuid VARCHAR(36) DEFAULT NULL,
  tag VARCHAR(100) DEFAULT NULL,
  hidden TINYINT(1) NOT NULL DEFAULT 0,
  shared TINYINT(1) NOT NULL DEFAULT 0,
  image_width INT DEFAULT NULL,
  image_height INT DEFAULT NULL
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

CREATE TABLE fof_upload_file_posts (
  file_id INT UNSIGNED NOT NULL,
  post_id INT UNSIGNED NOT NULL,
  PRIMARY KEY (file_id, post_id)
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

-- fof/reactions
-- Note: no unique index on `identifier` -- matching the real extension's own
-- create migration, which adds none. That absence is exactly why duplicate
-- identifiers used to insert silently and then collide in the picker (which
-- is an ItemList keyed by identifier), so the fixture must not "helpfully"
-- add one or it would hide the bug rather than reproduce it.
CREATE TABLE reactions (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  identifier VARCHAR(100) NOT NULL,
  type VARCHAR(100) DEFAULT NULL,
  enabled TINYINT(1) NOT NULL DEFAULT 1,
  display VARCHAR(100) DEFAULT NULL
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

-- The six reactions fof/reactions' own create migration seeds on install,
-- verbatim (identifier + type only; `enabled` defaults true and `display`
-- stays NULL). Present so a fixture run actually exercises the adopt/disable
-- path for them instead of starting from an unrealistically empty table.
INSERT INTO reactions (identifier, type) VALUES
  ('thumbsup','emoji'), ('thumbsdown','emoji'), ('laughing','emoji'),
  ('confused','emoji'), ('heart','emoji'), ('tada','emoji');

CREATE TABLE post_reactions (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  post_id INT UNSIGNED NOT NULL,
  user_id INT UNSIGNED NOT NULL,
  reaction_id INT UNSIGNED DEFAULT NULL,
  created_at DATETIME DEFAULT NULL,
  updated_at DATETIME DEFAULT NULL,
  -- Without this, migrate_reactions()'s per-row duplicate-check query does a
  -- full table scan that gets slower as the table grows — measured ~13x
  -- throughput loss on a real 207K-reaction dataset. A real fof/reactions
  -- migration almost certainly has an equivalent index; this fixture didn't
  -- until this was found mid-testing (see agents/performance.md).
  KEY idx_post_user (post_id, user_id)
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

-- fof/polls
CREATE TABLE polls (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  question VARCHAR(255) DEFAULT NULL,
  subtitle VARCHAR(255) DEFAULT NULL,
  image VARCHAR(255) DEFAULT NULL,
  image_alt VARCHAR(255) DEFAULT NULL,
  post_id INT UNSIGNED DEFAULT NULL,
  user_id INT UNSIGNED DEFAULT NULL,
  end_date DATETIME DEFAULT NULL,
  published_at DATETIME DEFAULT NULL,
  created_at DATETIME DEFAULT NULL,
  updated_at DATETIME DEFAULT NULL,
  vote_count INT NOT NULL DEFAULT 0,
  settings TEXT DEFAULT NULL,
  poll_group_id INT UNSIGNED DEFAULT NULL
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

CREATE TABLE poll_options (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  answer VARCHAR(255) DEFAULT NULL,
  poll_id INT UNSIGNED DEFAULT NULL,
  created_at DATETIME DEFAULT NULL,
  updated_at DATETIME DEFAULT NULL,
  vote_count INT NOT NULL DEFAULT 0,
  image_url VARCHAR(255) DEFAULT NULL
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

CREATE TABLE poll_votes (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  poll_id INT UNSIGNED DEFAULT NULL,
  option_id INT UNSIGNED DEFAULT NULL,
  user_id INT UNSIGNED DEFAULT NULL,
  created_at DATETIME DEFAULT NULL,
  updated_at DATETIME DEFAULT NULL
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

-- fof/masquerade (profile fields)
CREATE TABLE fof_masquerade_fields (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  name VARCHAR(255) DEFAULT NULL,
  description VARCHAR(255) DEFAULT NULL,
  required TINYINT(1) NOT NULL DEFAULT 0,
  validation VARCHAR(255) DEFAULT NULL,
  prefix VARCHAR(255) DEFAULT NULL,
  icon VARCHAR(255) DEFAULT NULL,
  sort INT NOT NULL DEFAULT 0,
  on_bio TINYINT(1) NOT NULL DEFAULT 0,
  is_restricted TINYINT(1) NOT NULL DEFAULT 0,   -- fof/masquerade 3.0.0+
  type VARCHAR(100) DEFAULT NULL,
  created_at DATETIME DEFAULT NULL,
  updated_at DATETIME DEFAULT NULL,
  deleted_at DATETIME DEFAULT NULL
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

CREATE TABLE fof_masquerade_answers (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  field_id INT UNSIGNED NOT NULL,
  user_id INT UNSIGNED NOT NULL,
  content TEXT DEFAULT NULL,
  created_at DATETIME DEFAULT NULL,
  updated_at DATETIME DEFAULT NULL,
  UNIQUE KEY masquerade_field_user_unique (field_id, user_id)
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

-- fof/flamoji (the-turk/flarum-flamoji v2.5.0+) -- schema verified directly
-- against its real create_custom_emojis_table migration + Emoji model.
CREATE TABLE custom_emojis (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  title VARCHAR(255) DEFAULT NULL,
  text_to_replace VARCHAR(255) DEFAULT NULL,
  category VARCHAR(255) DEFAULT NULL,
  path VARCHAR(255) NOT NULL
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

SET FOREIGN_KEY_CHECKS = 1;

-- fof/ignore-users: 2019_06_29_000000_create_ignored_users_table.
CREATE TABLE ignored_user (
  user_id INT UNSIGNED NOT NULL,
  ignored_user_id INT UNSIGNED NOT NULL,
  ignored_at TIMESTAMP NULL DEFAULT NULL,
  PRIMARY KEY (user_id, ignored_user_id),
  CONSTRAINT ignored_user_user_id_foreign FOREIGN KEY (user_id) REFERENCES users (id) ON DELETE CASCADE,
  CONSTRAINT ignored_user_ignored_user_id_foreign FOREIGN KEY (ignored_user_id) REFERENCES users (id) ON DELETE CASCADE
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

-- flarum/flags (bundled with Flarum): 2015_09_02_000000_create_flags_table, with time renamed to
-- created_at, reason_detail changed to TEXT, the foreign keys and the created_at index of its
-- later migrations.
CREATE TABLE flags (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  post_id INT UNSIGNED NOT NULL,
  type VARCHAR(255) NOT NULL,
  user_id INT UNSIGNED NULL,
  reason VARCHAR(255) NULL,
  reason_detail TEXT NULL,
  created_at DATETIME NOT NULL,
  KEY flags_created_at_index (created_at),
  CONSTRAINT flags_post_id_foreign FOREIGN KEY (post_id) REFERENCES posts (id) ON DELETE CASCADE,
  CONSTRAINT flags_user_id_foreign FOREIGN KEY (user_id) REFERENCES users (id) ON DELETE CASCADE
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

-- fof/best-answer 2.0.1: its discussions/tags/users columns, as its migrations leave them.
ALTER TABLE discussions
  ADD COLUMN best_answer_post_id INT UNSIGNED NULL,
  ADD COLUMN best_answer_user_id INT UNSIGNED NULL,
  ADD COLUMN best_answer_notified TINYINT(1) NULL,
  ADD COLUMN best_answer_set_at DATETIME NULL,
  ADD KEY discussions_best_answer_set_at_index (best_answer_set_at),
  ADD CONSTRAINT discussions_best_answer_post_id_foreign FOREIGN KEY (best_answer_post_id) REFERENCES posts (id) ON DELETE SET NULL,
  ADD CONSTRAINT discussions_best_answer_user_id_foreign FOREIGN KEY (best_answer_user_id) REFERENCES users (id) ON DELETE SET NULL;
ALTER TABLE tags
  ADD COLUMN is_qna TINYINT(1) NOT NULL DEFAULT 0,
  ADD COLUMN qna_reminders TINYINT(1) NOT NULL DEFAULT 0;
ALTER TABLE users ADD COLUMN best_answer_count INT UNSIGNED NULL DEFAULT NULL;

-- datlechin/flarum-birthdays v3.0.0 (after its 2026_10_27 visibility migration).
ALTER TABLE users
  ADD COLUMN birthday DATE NULL,
  ADD COLUMN show_birthday TINYINT(1) NULL DEFAULT 1,
  ADD COLUMN show_age TINYINT(1) NULL DEFAULT 0;

-- flarum/tags' tag_user, with fof/follow-tags 2.0.3's subscription column and timestamps.
CREATE TABLE tag_user (
  user_id INT UNSIGNED NOT NULL,
  tag_id INT UNSIGNED NOT NULL,
  marked_as_read_at DATETIME NULL,
  is_hidden TINYINT(1) NOT NULL DEFAULT 0,
  subscription ENUM('follow','lurk','ignore','hide') NULL,
  created_at TIMESTAMP NULL DEFAULT CURRENT_TIMESTAMP,
  updated_at TIMESTAMP NULL DEFAULT CURRENT_TIMESTAMP,
  PRIMARY KEY (user_id, tag_id),
  KEY tag_user_user_id_subscription_index (user_id, subscription),
  KEY tag_user_subscription_index (subscription),
  CONSTRAINT tag_user_user_id_foreign FOREIGN KEY (user_id) REFERENCES users (id) ON DELETE CASCADE,
  CONSTRAINT tag_user_tag_id_foreign FOREIGN KEY (tag_id) REFERENCES tags (id) ON DELETE CASCADE
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

-- ianm/follow-users 2.0.2.
CREATE TABLE user_followers (
  id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  user_id INT UNSIGNED NOT NULL,
  followed_user_id INT UNSIGNED NOT NULL,
  subscription ENUM('follow','lurk') NULL,
  created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP,
  updated_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP,
  KEY user_followers_user_id_followed_user_id_index (user_id, followed_user_id),
  CONSTRAINT user_followers_user_id_foreign FOREIGN KEY (user_id) REFERENCES users (id) ON DELETE CASCADE,
  CONSTRAINT user_followers_followed_user_id_foreign FOREIGN KEY (followed_user_id) REFERENCES users (id) ON DELETE CASCADE
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;

-- fof/moderator-warnings 2.0.1 (private_comment nullable since its 2025_12_18 migration).
CREATE TABLE warnings (
  id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
  user_id INT UNSIGNED NOT NULL,
  strikes INT NOT NULL,
  public_comment MEDIUMTEXT NOT NULL,
  private_comment MEDIUMTEXT NULL,
  created_at TIMESTAMP NULL,
  updated_at TIMESTAMP NULL,
  created_user_id INT UNSIGNED NULL,
  hidden_at DATETIME NULL,
  hidden_user_id INT UNSIGNED NULL,
  post_id INT UNSIGNED NULL,
  KEY user_id (user_id)
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4;
