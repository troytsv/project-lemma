"""Replay the independent path enumeration and exact exterior price."""
from collections import Counter

from open_price import main as check_prices, verify_open_price
from paths import enumerate_paths


def main():
    cycles, counts, closures, seven_paths = enumerate_paths()
    assert sum(counts.values()) == 1102 and max(counts) == 21
    assert [counts[n] for n in range(2, 8)] == [1] * 6
    assert Counter(map(len, cycles.values())) == {5: 1, 9: 1, 12: 1, 15: 1, 16: 1, 20: 1}
    assert closures == {5: 1, 9: 1, 12: 1, 15: 1, 16: 16, 20: 4}
    (seven_path,) = seven_paths
    checked = verify_open_price(seven_path)
    print(f"Open path states: {sum(counts.values())}. Canonical seven-paths: {len(seven_paths)}.")
    print(f"Seven-path demand {checked['lower']} exceeds exterior capacity {checked['upper']}.")
    check_prices()


if __name__ == "__main__":
    main()
