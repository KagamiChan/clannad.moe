"""Pytest configuration for Steam Python test parallelization via pytest-xdist."""
import pytest

# Heavy uncached test modules run concurrently on separate workers.
# All other Steam test modules share steam_paths.contexts() caching and run
# together in a single xdist_group to avoid redundant graph construction.
HEAVY_UNCACHED_FILES = frozenset({
    "test_kanon_graph.py",
    "test_steam_model.py",
    "test_steam_anchors.py",
    "test_steam_event_closure.py",
})


def pytest_collection_modifyitems(items):
    group_marker = pytest.mark.xdist_group(name="steam_contexts")
    for item in items:
        if item.path.name not in HEAVY_UNCACHED_FILES:
            item.add_marker(group_marker)
