from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from geolean.core.codec import raw_digest
from tools.replay_witnessed_campaign import FILES, STATISTICS_FILE, prepare_originals, replay


class WitnessedCampaignCustodyTests(TestCase):
    def setUp(self):
        folder = self.enterContext(TemporaryDirectory())
        self.root = Path(folder)
        self.paths = {role: self.root / name for role, name in FILES.items()}
        self.paths.update(approval=self.root / "approval.json", execution=self.root / "execution.json",
                          statistics=self.root / STATISTICS_FILE)
        for role, path in self.paths.items():
            path.write_bytes(role.encode())
        self.pins = {role: raw_digest(role.encode()) for role in self.paths}

    def original_pins(self):
        return {role: self.pins[role] for role in FILES}

    def select_alias(self, early, protected, form):
        if form == "digest":
            return self.pins[protected]
        self.paths[early].unlink()
        link = self.paths[early].symlink_to if form == "symlink" else self.paths[early].hardlink_to
        link(self.paths[protected])
        return self.pins[early]

    def test_each_early_original_refuses_protected_alias_before_open(self):
        for early in ("approval", "report", "procedure", "ledger"):
            for protected in ("outcomes", "statistics"):
                for form in ("digest", "symlink", "hardlink"):
                    with self.subTest(early=early, protected=protected, form=form):
                        pin = self.select_alias(early, protected, form)
                        originals = self.original_pins()
                        if early in originals:
                            originals[early] = pin
                        approval_pin = pin if early == "approval" else self.pins["approval"]
                        try:
                            with patch.object(Path, "open", side_effect=AssertionError("opened an original")):
                                with self.assertRaisesRegex(ValueError, "aliases a protected result"):
                                    prepare_originals(self.root, originals, self.paths["approval"], approval_pin,
                                                      self.pins["approval"], execution=b"execution",
                                                      statistics_pin=self.pins["statistics"])
                        finally:
                            self.paths[early].unlink()
                            self.paths[early].write_bytes(early.encode())

    def test_replay_refuses_protected_execution_alias_before_open(self):
        for protected in ("outcomes", "statistics"):
            for form in ("digest", "symlink", "hardlink"):
                with self.subTest(protected=protected, form=form):
                    pin = self.select_alias("execution", protected, form)
                    try:
                        with patch.object(Path, "open", side_effect=AssertionError("opened an original")):
                            with self.assertRaisesRegex(ValueError, "aliases a protected result"):
                                replay(self.root, self.original_pins(), self.paths["approval"],
                                       self.pins["approval"], self.pins["approval"], "/unused", 30,
                                       execution_path=self.paths["execution"], execution_pin=pin,
                                       statistics_pin=self.pins["statistics"])
                    finally:
                        self.paths["execution"].unlink()
                        self.paths["execution"].write_bytes(b"execution")

    def test_nonstatistical_replay_refuses_existing_statistics_alias_before_open(self):
        for early in ("approval", "report", "procedure", "ledger"):
            for form in ("symlink", "hardlink"):
                with self.subTest(early=early, form=form):
                    self.select_alias(early, "statistics", form)
                    try:
                        with patch.object(Path, "open", side_effect=AssertionError("opened an original")):
                            with self.assertRaisesRegex(ValueError, "aliases a protected result"):
                                replay(self.root, self.original_pins(), self.paths["approval"],
                                       self.pins["approval"], self.pins["approval"], "/unused", 30)
                    finally:
                        self.paths[early].unlink()
                        self.paths[early].write_bytes(early.encode())

    def test_nonstatistical_replay_refuses_canonical_statistics_path_before_open(self):
        statistics = self.paths["statistics"]
        with patch.object(Path, "open", side_effect=AssertionError("opened an original")):
            for present in (True, False):
                with self.subTest(present=present):
                    if not present:
                        statistics.unlink()
                    with self.assertRaisesRegex(ValueError, "aliases a protected result"):
                        replay(self.root, self.original_pins(), statistics, self.pins["approval"],
                               self.pins["approval"], "/unused", 30)

    def test_nonstatistical_replay_allows_an_absent_statistics_file(self):
        self.paths["statistics"].unlink()

        def stop_at_approval(path, mode):
            self.assertEqual(path, self.paths["approval"])
            self.assertEqual(mode, "rb")
            raise ValueError("reached the selected approval")

        with patch.object(Path, "open", autospec=True, side_effect=stop_at_approval):
            with self.assertRaisesRegex(ValueError, "reached the selected approval"):
                replay(self.root, self.original_pins(), self.paths["approval"],
                       self.pins["approval"], self.pins["approval"], "/unused", 30)

    def test_supplied_execution_document_cannot_match_protected_digest(self):
        for protected in ("outcomes", "statistics"):
            with self.subTest(protected=protected):
                with patch.object(Path, "open", side_effect=AssertionError("opened an original")):
                    with self.assertRaisesRegex(ValueError, "execution aliases a protected result"):
                        prepare_originals(self.root, self.original_pins(), self.paths["approval"],
                                          self.pins["approval"], self.pins["approval"],
                                          execution=protected.encode(), statistics_pin=self.pins["statistics"])

    def test_descriptor_alias_after_preflight_is_refused_before_read(self):
        original_open = Path.open
        approval, outcomes = self.paths["approval"], self.paths["outcomes"]
        for move in (False, True):
            with self.subTest(move=move):
                def rebound(path, mode):
                    self.assertEqual(path, approval)
                    approval.unlink()
                    if move:
                        outcomes.rename(approval)
                    else:
                        approval.hardlink_to(outcomes)
                    entered = original_open(path, mode)
                    self.addCleanup(entered.close)
                    self.enterContext(patch.object(entered, "read", side_effect=AssertionError("read result")))
                    return entered

                with patch.object(Path, "open", autospec=True, side_effect=rebound):
                    with self.assertRaisesRegex(ValueError, "aliases a protected result"):
                        prepare_originals(self.root, self.original_pins(), approval, self.pins["approval"],
                                          self.pins["approval"])
                approval.unlink()
                approval.write_bytes(b"approval")
                if move:
                    outcomes.write_bytes(b"outcomes")
