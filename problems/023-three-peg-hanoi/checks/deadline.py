"""Changed-rule deadlines on whole boards and two independent graph encodings."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import generate
import replay
import switch_test

if not __debug__:
    raise RuntimeError("assertions required")


def after_switch(state):
    # The opening counts. Only a change *after* an earlier move clears history.
    previous = state[1]
    return {name: (board, disk, () if previous and previous != disk else past)
            for name, (board, disk, past) in replay.moves(state).items()}


def within(state, first, turns):
    if replay.terminal(state):
        return first  # the second player just moved
    if turns == 0:
        return False
    choices = after_switch(state)
    assert choices
    combine = all if first else any
    return combine(within(child, not first, turns-1) for child in choices.values())


def delay(n):
    opening = replay.opening(n)
    assert set(after_switch(opening)) == {"12", "13"}
    if n == 1:
        assert all(map(replay.terminal, after_switch(opening).values()))
        return
    replies = after_switch(after_switch(opening)["12"])
    assert set(replies) == {"13", "23"}
    assert not any(map(replay.terminal, replies.values()))
    if n == 2:
        return
    for move, answer, word in [("23", "12", "321"), ("13", "23", "331")]:
        third = after_switch(replies[move])[answer]
        board, last, past = third
        positions = "".join(str(peg+1) for i in range(1, n+1)
                            for peg, stack in enumerate(board) if i in stack)
        assert positions == word+"1"*(n-3) and last and not past
        fourth = after_switch(third)
        assert fourth and not any(map(replay.terminal, fourth.values()))
    # The unused third move in the second branch does allow a win on turn four.
    early = after_switch(replies["13"])["13"]
    assert replay.terminal(after_switch(early)["12"])


for n in range(1, 8):
    delay(n)
    opening = replay.opening(n)
    correct = [d for d in range(8) if within(opening, True, d)]
    assert correct == ([] if n == 1 else list(range(4 if n == 2 else 6, 8)))
    root, vectors = switch_test.vectors(n)
    stacks = switch_test.stacks(n)
    assert {u: set(v) for u, v in stacks.items()} == {u: set(v.values()) for u, v in vectors.items()}
    values = replay.attractor(stacks)
    replay.check_labels(stacks, values)
    assert values == generate.outcome(vectors)
    assert values[root] == (("W", 1) if n == 1 else ("L", min(correct)))
    print(n, len(values), values[root], "second wins within", correct, "among budgets 0..7")
for n in (12, 31, 100):
    delay(n)
print("PASS both delaying responses, contrasting early finish and exact deadline controls")
