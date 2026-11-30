"""Compose the complete v2 Time-Geology replay from the same publication."""

import os

from geolean.core.codec import decode
from tools.render_time_geology_fit_chronology import _prepare_fit_selection
from tools.render_time_geology_material_law import _extend_selection
from tools.render_time_geology_receiver_input import LIMITS, MANIFEST, _open_directory, _read


def select_replay_files(directory, publication_pin):
    root = _open_directory(directory)
    try:
        manifest = decode(_read(root, MANIFEST, publication_pin), LIMITS)
        objects = _open_directory("objects", root)
        try:
            files, denied = _prepare_fit_selection(manifest, publication_pin, objects)
            return _extend_selection(manifest, objects, files, denied=denied, audit_methods=False)
        finally:
            os.close(objects)
    finally:
        os.close(root)
