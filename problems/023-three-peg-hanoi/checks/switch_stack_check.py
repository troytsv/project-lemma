"""Replay only the four leaves of the EC5 switch-history strategy."""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import permutations
from typing import NamedTuple
import json

SIZES = (5, 6, 7, 12, 31, 100)
PEGS = (1, 2, 3)
SHIFT = str.maketrans("23", "32")
PRINTED = (
    ("12", "13", "13", "12"),
    ("12", "13", "23", "23", "13", "12"),
)


def reflect(edges):
    return tuple("".join(sorted(edge.translate(SHIFT))) for edge in edges)


LINES = PRINTED + tuple(map(reflect, PRINTED))


class State(NamedTuple):
    stacks: tuple
    last: int | None
    earlier: tuple
    started: bool


class Move(NamedTuple):
    disk: int
    source: int
    target: int

    @property
    def edge(self):
        return "".join(map(str, sorted((self.source, self.target))))

    @property
    def label(self):
        return f"{self.disk}:{self.source}->{self.target}"


class Choices(NamedTuple):
    ordered: dict
    repeats: tuple
    priority: tuple
    legal: tuple


class StrategyError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise StrategyError(message)


def initial(disks):
    return State((tuple(range(disks, 0, -1)), (), ()), None, (), False)


def finished(state):
    return state.started and sum(bool(stack) for stack in state.stacks) == 1


def choices(state, erase_on_switch):
    """Enumerate literal transfers before, during and after both rule filters."""
    ordinary, repeats, priority = {}, [], []
    if finished(state):
        return Choices(ordinary, (), (), ())
    stacks = state.stacks
    for source, target in permutations(PEGS, 2):
        src, dst = stacks[source - 1], stacks[target - 1]
        if not src or (dst and src[-1] > dst[-1]):
            continue
        disk = src[-1]
        move = Move(disk, source, target)
        placed = list(stacks)
        placed[source - 1] = src[:-1]
        placed[target - 1] = dst + (disk,)
        board = tuple(placed)
        if disk == state.last and board in state.earlier:
            repeats.append(move)
            continue
        if disk == state.last:
            earlier = state.earlier + (stacks,)
        elif state.last is None or not erase_on_switch:
            earlier = (stacks,)
        else:
            earlier = ()
        ordinary[move] = State(board, disk, earlier, state.started or disk == 1)
        if dst and dst[-1] == disk + 1:
            priority.append(move)
    legal = priority or list(ordinary)
    return Choices(ordinary, tuple(repeats), tuple(priority), tuple(legal))


def by_edge(moves):
    result = {move.edge: move for move in moves}
    require(len(result) == len(moves), "an unordered peg pair has two legal directions")
    return result


def labels(moves):
    return sorted(move.label for move in moves)


def verify_tree(disks, lines, erase_on_switch=True):
    """Expand every printed prefix. Even turns choose; odd turns are exhaustive."""
    branches = defaultdict(set)
    for line in lines:
        for i, edge in enumerate(line):
            branches[line[:i]].add(edge)
        branches[line]
    states = {(): initial(disks)}
    rows = {}
    for prefix, planned in sorted(branches.items(), key=lambda item: (len(item[0]), item[0])):
        state = states[prefix]
        options = choices(state, erase_on_switch)
        legal = by_edge(options.legal)
        turn = len(prefix) + 1
        where = " ".join(prefix) or "(opening)"
        if not planned:
            require(finished(state) and not legal and turn % 2 == 1 and len(prefix) <= 6,
                    f"prefix {where}: leaf without a second-player win within six turns")
        elif turn % 2 == 1:
            require(planned == set(legal),
                    f"prefix {where}: first-player coverage {sorted(planned)} vs {sorted(legal)}")
        else:
            require(len(planned) == 1 and planned <= legal.keys(),
                    f"prefix {where}: second player's plan {sorted(planned)} vs {sorted(legal)}")
        rows[prefix] = dict(turn=turn, tops=[stack[-1] if stack else None for stack in state.stacks],
                            last=state.last, prior_boards=len(state.earlier),
                            repeats=labels(options.repeats), after_repeats=labels(options.ordered),
                            compulsory=labels(options.priority), legal=labels(options.legal),
                            selected=labels(legal[edge] for edge in planned),
                            unused=labels(move for edge, move in legal.items() if edge not in planned),
                            finished=finished(state))
        for edge in planned:
            states[prefix + (edge,)] = options.ordered[legal[edge]]
    return rows


def at_prefix(disks, prefix, erase_on_switch):
    state = initial(disks)
    for edge in prefix:
        options = choices(state, erase_on_switch)
        legal = by_edge(options.legal)
        require(edge in legal, f"unexpected illegal control prefix {prefix}, move {edge}")
        state = options.ordered[legal[edge]]
    return choices(state, erase_on_switch)


def verify_controls(disks, rows):
    turn_three = ("12", "13")
    long_turn_four = turn_three + ("23",)
    long_turn_five = long_turn_four + ("23",)
    require(rows[turn_three]["compulsory"] == ["1:2->3", "2:3->1"],
            "altered turn three lacks the two specific compulsory moves")
    require(rows[long_turn_five]["legal"] == ["2:3->1"] and
            rows[long_turn_five]["repeats"] == ["1:2->3"],
            "the longer branch does not force disk 2 on turn five")

    normal_three = at_prefix(disks, turn_three, False)
    normal_four = at_prefix(disks, long_turn_four, False)
    require(labels(normal_three.legal) == ["1:2->3"] and
            labels(normal_three.repeats) == ["2:3->1"],
            "normal-history reversal control failed")
    require(labels(normal_four.legal) == ["1:3->1", "3:1->2"] and
            labels(normal_four.repeats) == ["1:3->2"],
            "normal-history longer branch control failed")

    try:
        verify_tree(disks, LINES, erase_on_switch=False)
    except StrategyError as error:
        require("prefix 12 13: first-player coverage" in str(error),
                f"normal history failed at an unexpected node: {error}")
    else:
        raise StrategyError("normal history accepted the altered strategy")

    rejected = []
    for missing in LINES:
        try:
            verify_tree(disks, tuple(line for line in LINES if line != missing))
        except StrategyError as error:
            prefix = " ".join(missing[:2])
            require(f"prefix {prefix}: first-player coverage" in str(error),
                    f"tie mutation failed at an unexpected node: {error}")
            rejected.append(" ".join(missing))
        else:
            raise StrategyError(f"omitting a compulsory sibling was accepted: {missing}")
    return dict(
        normal_turn_three=dict(legal=labels(normal_three.legal), repeats=labels(normal_three.repeats)),
        normal_long_turn_four=dict(legal=labels(normal_four.legal), repeats=labels(normal_four.repeats)),
        missing_tie_leaves_rejected=rejected,
    )


def replay(disks, details):
    rows = verify_tree(disks, LINES)
    expect_larger = {
        (("12", "13", "23"), "3:1->2"),
        (("13", "12", "23"), "3:1->3"),
    }
    larger = {(prefix, move) for prefix, row in rows.items() for move in row["legal"]
              if int(move.split(":")[0]) > 2}
    require(larger == expect_larger and all(move in rows[prefix]["unused"]
                                           for prefix, move in larger),
            f"unexpected larger-disk moves: {larger}")
    tally = dict(prefixes=len(rows), terminal=sum(row["finished"] for row in rows.values()),
                 first_turns=sum(not row["finished"] and row["turn"] % 2 for row in rows.values()),
                 second_turns=sum(not row["finished"] and row["turn"] % 2 == 0 for row in rows.values()),
                 legal_moves=sum(len(row["legal"]) for row in rows.values()),
                 selected=sum(len(row["selected"]) for row in rows.values()),
                 unused=sum(len(row["unused"]) for row in rows.values()))
    require(tuple(tally.values()) == (17, 4, 5, 8, 22, 16, 6),
            f"unexpected prefix tally: {tally}")
    result = dict(disks=disks, **tally, win_lengths=sorted(len(p) for p in rows if rows[p]["finished"]),
                  larger_disk_options=[
        dict(prefix=" ".join(prefix), move=move) for prefix, move in sorted(larger)
    ], controls=verify_controls(disks, rows))
    if details:
        result["rows"] = {" ".join(prefix) or "(opening)": row for prefix, row in rows.items()}
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true", help="emit every literal prefix and move set")
    args = parser.parse_args()
    print(json.dumps([replay(disks, args.details) for disks in SIZES], indent=2))


if __name__ == "__main__":
    main()
