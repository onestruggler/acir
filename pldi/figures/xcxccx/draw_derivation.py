#!/usr/bin/env python3
"""Draw the example derivation of Section 6 (fig:xcxccx-derivation) and
check everything that the text says about it.

The example is one of the 105 relations between the cycles: Lafont's
relation that a cycle has order three, for the cycle of the points
9, 10, 11,

    omega_9 omega_9 omega_9 = 1,

whose translation is the equation Omega_9 Omega_9 Omega_9 = 1 between
four-wire circuits.  Its generated derivation (order-9 in
Four/Part8.agda) is drawn as a chain of circuits:

  (1)  each Omega_9, the commutator A B A B of fig:xcxccx-canon, is the
       commutator P Q P Q                             (lemma F480)
  (2)  P Q P Q P = c Q P Q c, twice    (macro_L1.json, found by search)
  (3)  Q c Q c Q = P', on the wires 0 1 3
  (4)  P P' = P' P                                    (pair lemma P97)
  (5)  P P = 1, on the wires 0 1 2
  (6)  c Q P' Q c Q = 1, on the wires 0 1 3

Steps (2) to (6) are the relator `order` of gen/search (order.py: the
lemmas L1, L1 and Tz, then three-wire steps), Z455 in the Agda.

Writes, next to this file,

  deriv-lafont-l.tex, deriv-lafont-r.tex   Lafont's relation, one strand
                                           for each point
  deriv-lemma-l.tex, deriv-lemma-r.tex     the lemma of step (2)
  deriv-0.tex .. deriv-6.tex               the circuits of the chain

Every step is checked on the sixteen states and against the stored
results of the search, the generated Agda is read and all 788
derivations are replayed on strings, and the numbers that the text
quotes are asserted.  Python 3, no dependencies:
python draw_derivation.py

Conventions as in draw_canon.py.  A letter of the Agda is a generator on
four wires (Letters.agda): a b d f are X on the wires 0 1 2 3; c e g are
CX with target 0 1 2 and the control one wire up; s t u swap the wires
0 1, 1 2, 2 3; T U are CCX with target 0 1 and the controls above it.
"""
import glob
import json
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
OUT = Path(__file__).resolve().parent
sys.path.insert(0, str(OUT))
import draw_canon as D          # noqa: E402
import draw_lafont as L         # noqa: E402

AGDA = OUT.parents[2] / 'Examples' / 'Groups' / 'Alt16-RevCir'
SEARCH = AGDA / 'gen' / 'search'

X, SW, CCX = D.X, D.SW, D.CCX
LETTER = {'a': X(0), 'b': X(1), 'd': X(2), 'f': X(3),
          'c': X(0, (1, 1)), 'e': X(1, (2, 1)), 'g': X(2, (3, 1)),
          's': SW(0), 't': SW(1), 'u': SW(2),
          'T': X(0, (2, 1), (1, 1)), 'U': X(1, (3, 1), (2, 1))}
UP = str.maketrans('abdcestT', 'bdfegtuU')       # three wires, one wire up


def gates(word):
    return [LETTER[x] for x in word]


def wires(word):
    return {w for g in word for w in [g[1]] + [c for c, _ in g[2]]}


# ---------------------------------------------------------------------
# The generated derivations: Four/Part*.agda.

def part_no(path):
    return int(re.search(r'Part(\d+)', path).group(1))


def read_lemmas():
    lemmas, comments = {}, []
    for path in sorted(glob.glob(str(AGDA / 'Four' / 'Part*.agda')), key=part_no):
        lines = Path(path).read_text(encoding='utf-8').splitlines()
        i = 0
        while i < len(lines):
            m = re.match(r'^(\S+) = deriveℓ "([^"]*)" "([^"]*)"$', lines[i])
            if m:
                name, l, r = m.groups()
                assert lines[i - 1] == name + ' : Eqn 4', name
                comments.append(lines[i - 2])
                steps = []
                i += 1
                while lines[i].strip() != 'refl':
                    s = lines[i].strip()
                    assert s[0] in '(∷', s
                    s = s[1:].strip()
                    if s != '[])':
                        steps.append(s)
                    i += 1
                lemmas[name] = (l, r, steps)
            i += 1
    return lemmas, comments


def external():
    """The equations of FourWire.agda that the derivations cite."""
    names = {'x0': 'a', 'x1': 'b', 'x2': 'd', 'x3': 'f', 'cx0': 'c',
             'cx1': 'e', 'cx2': 'g', 'ex0': 's', 'ex1': 't', 'ex2': 'u',
             'ccx0': 'T', 'ccx1': 'U'}
    src = (AGDA / 'FourWire.agda').read_text(encoding='utf-8')
    out = {}
    for m in re.finditer(r'^(\S+) = eqnʷ\s*\(([^)]*)\)\s*\(([^)]*)\)', src, re.M):
        def word(x):
            return ''.join(names[y] for y in re.split(r'\s*∷\s*', x.strip())
                           if y != '[]')
        out[m.group(1)] = (word(m.group(2)), word(m.group(3)))
    return out


def step(word, s, sides):
    """One step of the engine, on a string."""
    def at(i, l, r):
        assert word[i:i + len(l)] == l, (s, word)
        return word[:i] + r + word[i + len(l):]
    m = re.match(r'^(rw|rwˢ) (\d+) (\S+)$', s)
    if m:
        l, r = sides[m.group(3)][:2]
        return at(int(m.group(2)), *((l, r) if m.group(1) == 'rw' else (r, l)))
    m = re.match(r'^(bo|hs|to) (\d+) "([^"]*)" "([^"]*)"$', s)
    if m:
        l, r = m.group(3), m.group(4)
        if m.group(1) == 'to':
            l, r = l.translate(UP), r.translate(UP)
        return at(int(m.group(2)), l, r)
    m = re.match(r'^fr (\d+) "([^"]*)" "([^"]*)" "([^"]*)" "([^"]*)"$', s)
    assert m, s
    i, p, q, b, c = m.groups()
    return at(int(i), p + b + p[::-1], q + c + q[::-1])


def cited(steps):
    return [m.group(1) for s in steps
            for m in [re.match(r'^rwˢ? \d+ (\S+)$', s)] if m]


def closure(name, lemmas, seen):
    if name in lemmas and name not in seen:
        seen.add(name)
        for x in cited(lemmas[name][2]):
            closure(x, lemmas, seen)
    return seen


# ---------------------------------------------------------------------
# The stored results of the search: gen/search/*.json.  A placed gate is
# named there by its controls and its target, `0~3>1` for the gate with
# target 1, a filled control on wire 0 and an open control on wire 3.

def named(s):
    m = re.fullmatch(r'((?:~?\d)*)>(\d)', s)
    assert m, s
    return X(int(m.group(2)), *((int(w), 0 if neg else 1)
                                for neg, w in re.findall(r'(~?)(\d)', m.group(1))))


def stored(name):
    d = json.load(open(SEARCH / ('macro_%s.json' % name)))
    assert d['found'] and d['checked'], name

    def word(ids):
        return [named(d['gates'][i]) for i in ids]
    return d, word


# ---------------------------------------------------------------------
# The example.

A = X(1, (3, 1), (0, 1))        # Omega_9 = A B A B, as fig:xcxccx-canon has it
B = CCX
P = X(1, (2, 1), (0, 1))        # Omega_9 = P Q P Q
Q = X(0, (3, 1), (1, 1))
CN = X(1, (0, 1))               # c, the CNOT from wire 0 to wire 1
P1 = X(1, (3, 1), (0, 1))       # P'
NAME = {P: 'P', Q: 'Q', CN: 'c', P1: "P'"}

LEMMA = ([P, Q, P, Q, P], [CN, Q, P, Q, CN])


def chain():
    """The circuits of the figure, each cut into the groups that are drawn
    a little apart, and the check of the step that leads to the next."""
    perm, IDENT = D.perm, D.IDENT
    l, r = LEMMA
    r0 = [A, B] * 6
    r1 = [P, Q] * 6
    assert perm([A, B] * 2) == perm([P, Q] * 2) == D.omega(9)            # (1)
    assert r1[0:5] == l and r1[6:11] == l and perm(l) == perm(r)         # (2)
    r2 = r + r1[5:6] + r + r1[11:]
    assert r2[3:8] == [Q, CN, Q, CN, Q] and perm(r2[3:8]) == perm([P1])  # (3)
    assert wires(r2[3:8] + [P1]) == {0, 1, 3}
    r3 = r2[:3] + [P1] + r2[8:]
    assert r3[2:4] == [P, P1] and perm([P, P1]) == perm([P1, P])         # (4)
    r4 = r3[:2] + [P1, P] + r3[4:]
    assert r4[3:5] == [P, P] and wires([P]) == {0, 1, 2}                 # (5)
    r5 = r4[:3] + r4[5:]
    assert r5 == [CN, Q, P1, Q, CN, Q]                                   # (6)
    assert perm(r5) == IDENT and wires(r5) == {0, 1, 3}
    for row in (r0, r1, r2, r3, r4, r5):
        assert perm(row) == IDENT
    return [[r0[0:4], r0[4:8], r0[8:12]],
            [r1[0:5], r1[5:6], r1[6:11], r1[11:12]],
            [r2[0:3], r2[3:8], r2[8:12]],
            [r3[0:2], r3[2:4], r3[4:8]],
            [r4[0:3], r4[3:5], r4[5:8]],
            [r5],
            [[]]]


# ---------------------------------------------------------------------
# Drawing: draw_canon's picture, with the name of a gate under it.

def circuit(name, groups, brace=None, letters=True, wires_=False):
    pic = D.picture([(brace, [[g] for g in grp] or [[]]) for grp in groups],
                    labels=wires_)
    extra, k = [], 0
    for gi, grp in enumerate(groups):
        for g in grp:
            if letters:
                x = D.MARGIN + gi * D.GAP + (k + .5) * D.SPACING
                extra.append(r'\node[anchor=north,font=\scriptsize,inner sep=0pt] at (%.3f,%.3f) {$%s$};'
                             % (x, -3 * D.WIRESTEP - .17, NAME[g]))
            k += 1
    end = r'\end{tikzpicture}'
    assert pic.endswith(end)
    pic = pic[:-len(end)] + ''.join(e + '\n' for e in extra) + end
    save(name, pic)


def save(name, pic):
    (OUT / (name + '.tex')).write_text(
        '% Generated by draw_derivation.py.\n' + pic + '\n',
        encoding='utf-8', newline='\r\n')          # the files are kept CRLF


def main():
    perm, mul, omega, IDENT = D.perm, D.mul, D.omega, D.IDENT

    # The positions, as Section 6.2 lists them.
    assert ['%04d' % int(bin(s)[2:]) for s in D.GRAY] == (
        '0000 0001 0011 0010 0110 0111 0101 0100 '
        '1100 1101 1111 1110 1010 1011 1001 1000').split()
    # The Toffoli gate flips wire 0 where the wires 2 and 1 are 1.
    swaps = [(i, x) for i, x in enumerate(perm([CCX])) if i < x]
    assert swaps == [(4, 5), (10, 11)]
    assert [D.GRAY[i] for i in (4, 5, 10, 11)] == [0b0110, 0b0111, 0b1111, 0b1110]

    # Lafont's relation, and its translation.
    assert mul(mul(omega(9), omega(9)), omega(9)) == IDENT
    assert perm(D.OMEGA[9]) == omega(9) and D.form(9) == [A, B] * 2
    # P and Q are A and B with the wires 2 and 3 exchanged.
    assert [D.rename(g, 2, 3) for g in (A, B)] == [P, Q]
    rows = chain()

    # The search: the lemma of step (2), the lemma behind steps (3) to
    # (5), the relator of the order relation composed from them, the two
    # forms of the cycle, and the pair lemma of step (4).
    d, word = stored('L1')
    assert (word(d['lhs']), word(d['rhs'])) == LEMMA and len(d['steps']) == 27
    d, word = stored('Tz')
    block = [Q, CN, Q, CN, Q]
    assert (word(d['lhs']), word(d['rhs'])) == ([P] + block, block + [P])
    first = d['steps'][0]
    assert first['kind'] == 'narrow' and word(first['new']) == [P1]
    assert word(first['lin'])[first['i']:first['j']] == block
    assert [(word(s['old']), word(s['new'])) for s in d['steps']
            if s['kind'] == 'pair'] == [([P, P1], [P1, P])]
    d, word = stored('order')
    assert d['composed_from'] == ['L1', 'L1', 'Tz']
    assert word(d['relator']) == [P, Q] * 6 and len(d['steps']) == 77
    d, word = stored('F')
    assert (word(d['lhs']), word(d['rhs'])) == ([P, Q] * 2, [A, B] * 2)
    assert len(d['steps']) == 17
    boot = json.load(open(SEARCH / 'boot.json'))['derived']
    # Two Toffoli gates with one target and one common control: P, P' are
    # the pair `12>0 , 13>0` with the wires 0 and 1 exchanged.
    assert [D.rename(named(x), 0, 1) for x in ('12>0', '13>0')] == [X(1, (2, 1), (0, 1)), P1]
    assert len(boot['12>0 , 13>0']['steps']) == 54

    # The generated derivations: every one replays, on strings.
    lemmas, comments = read_lemmas()
    sides = dict(external())
    sides.update(lemmas)
    for name, (l, r, steps) in lemmas.items():
        w = l
        for s in steps:
            w = step(w, s, sides)
        assert w == r, name
    total = sum(len(steps) for _, _, steps in lemmas.values())
    assert (len(lemmas), total) == (788, 15607)

    # order-9, as the chain reads it: the cycle unfolds to A B A B, that
    # is P Q P Q, and (P Q)^6 is the relator Z455.
    cyc, ab, pq = 'suT' * 4, 'suTusT' * 2, 'sTsuTu' * 2
    assert gates(cyc) == D.OMEGA[9]
    for w, g in (('suTus', A), ('T', B), ('sTs', P), ('uTu', Q)):
        assert perm(gates(w)) == perm([g]), w
    assert lemmas['order-9'] == (cyc * 3, '', [
        'rw 0 cycle9', 'rwˢ 0 F480', 'rw 12 cycle9', 'rwˢ 12 F480',
        'rw 24 cycle9', 'rwˢ 24 F480', 'rw 0 Z455'])
    assert lemmas['cycle9'][:2] == (cyc, ab)
    assert lemmas['F480'][:2] == (pq, ab)
    assert lemmas['Z455'][:2] == (pq * 3, '') and len(lemmas['Z455'][2]) == 311
    assert lemmas['P97'][:2] == ('sTssuTus' * 2, '')       # (P P')^2
    assert 'P97' in cited(lemmas['Z455'][2])
    # The other thirteen order relations are transported from this one.
    moved = [int(m.group(1)) for c in comments
             for m in [re.match(r'^-- relator of order-(\d+), from order$', c)] if m]
    assert sorted(moved) == [i for i in range(14) if i != 9]

    # The sizes that the text quotes.
    dep = closure('order-9', lemmas, set())
    size = (len(dep), sum(len(lemmas[x][2]) for x in dep))
    assert size == (76, 1149), size

    # The figure.  (a) Lafont's relation on the points 9, 10, 11.
    names = ['9', '10', '11']
    left, ends = L.picture([(r'\omega_9', [0])] * 3, 3, step=.36, width=.5,
                           names=names)
    right, ends_r = L.picture([(None, [])], 3, step=.36, width=.5, names=names)
    assert ends == ends_r == (0, 1, 2)
    save('deriv-lafont-l', left)
    save('deriv-lafont-r', right)
    # (b) The lemma of step (2).
    circuit('deriv-lemma-l', [LEMMA[0]], wires_=True)
    circuit('deriv-lemma-r', [LEMMA[1]])
    # (c) The chain.
    circuit('deriv-0', rows[0], brace=r'\Omega_9', letters=False, wires_=True)
    for k in range(1, 7):
        circuit('deriv-%d' % k, rows[k])
    print('PASS: the positions, the order relation of the cycle 9 and the six steps')
    print('      of its derivation, the stored searches (27, 17, 54 and 77 moves),')
    print('      %d derivations of %d steps replayed, order-9 uses %d of them in %d steps'
          % (len(lemmas), total, size[0], size[1]))
    print('Wrote deriv-lafont-l, deriv-lafont-r, deriv-lemma-l, deriv-lemma-r, deriv-0 .. deriv-6')


if __name__ == '__main__':
    main()
