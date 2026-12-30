import pytest


@pytest.fixture(autouse=True)
def own_cache(tmp_path_factory: pytest.TempPathFactory, monkeypatch: pytest.MonkeyPatch) -> None:
    """Proofs from one test are not remembered in the next."""
    monkeypatch.setenv("PYPROVEN_CACHE", str(tmp_path_factory.mktemp("cache")))
