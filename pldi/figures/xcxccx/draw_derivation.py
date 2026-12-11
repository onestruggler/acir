#!/usr/bin/env python3
"""Draw the example derivation of Section 6 (fig:xcxccx-derivation) and
check everything that the text says about it.

The example is the gate equation of the Toffoli gate, one of the 111
equations of the translated relation:

    CCX = Omega_5 Omega_4  Omega_7 Omega_6  Omega_9 Omega_8.

Its generated derivation (gate-CCX0 in Four/Part14.agda) rewrites CCX to
t_4 t_6 t_8 and each t_i to Omega_{i+1} Omega_i.  The figure shows the
lemma behind the first step, G752: the word CCX t_8 t_6 t_4 is reduced
to the empty word, in three moves of the search and in eleven steps of
the engine.

Writes, next to this file,

  deriv-move-0.tex .. deriv-move-3.tex   the words of the three moves
  deriv-steps.tex                        G752 as Agda has it, with the
                                         word after each step

The steps are read from the Agda source and replayed here, on strings
and on the sixteen states, and so are all 788 generated derivations;
the numbers that the text quotes are asserted.  Python 3, no
dependencies:  python draw_derivation.py

Conventions as in draw_canon.py.  A letter is a generator on four wires
(Letters.agda): a b d f are X on the wires 0 1 2 3; c e g are CX with
target 0 1 2 and the control one wire up; s t u swap the wires 0 1, 1 2,
2 3; T U are CCX with target 0 1 and the controls above it.
"""
import glob
import os
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
OUT = Path(__file__).resolve().parent
sys.path.insert(0, str(OUT))
import draw_canon as D          # noqa: E402

AGDA = OUT.parents[2] / 'Examples' / 'Groups' / 'Alt16-RevCir'

X, SW, CCX = D.X, D.SW, D.CCX
LETTER = {'a': X(0), 'b': X(1), 'd': X(2), 'f': X(3),
          'c': X(0, (1, 1)), 'e': X(1, (2, 1)), 'g': X(2, (3, 1)),
          's': SW(0), 't': SW(1), 'u': SW(2),
          'T': X(0, (2, 1), (1, 1)), 'U': X(1, (3, 1), (2, 1))}
UP = str.maketrans('abdcestT', 'bdfegtuU')       # three wires, one wire up


def gates(word):
    return [LETTER[x] for x in word]


# ---------------------------------------------------------------------
# The generated derivations: Four/Part*.agda.

def part_no(path):
    return int(re.search(r'Part(\d+)', path).group(1))


def read_lemmas():
    lemmas = {}
    for path in sorted(glob.glob(str(AGDA / 'Four' / 'Part*.agda')), key=part_no):
        lines = Path(path).read_text(encoding='utf-8').splitlines()
        i = 0
        while i < len(lines):
            m = re.match(r'^(\S+) = deriveℓ "([^"]*)" "([^"]*)"$', lines[i])
            if m:
                name, l, r = m.groups()
                assert lines[i - 1] == name + ' : Eqn 4', name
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
    return lemmas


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
# Drawing: draw_canon's picture, with a label under a gate.

def write(name, columns, labels=None, wires=False):
    """columns: the gates, one for each column; labels: column -> text."""
    pic = D.picture([(None, [[g] for g in columns] or [[]])], labels=wires)
    extra = []
    for k, text in sorted((labels or {}).items()):
        x = D.MARGIN + D.SPACING / 2 + k * D.SPACING
        extra.append(r'\node[anchor=north,font=\scriptsize,inner sep=0pt] at (%.3f,%.3f) {$%s$};'
                     % (x, -3 * D.WIRESTEP - .17, text))
    end = r'\end{tikzpicture}'
    assert pic.endswith(end)
    pic = pic[:-len(end)] + ''.join(e + '\n' for e in extra) + end
    (OUT / (name + '.tex')).write_text(
        '% Generated by draw_derivation.py.\n' + pic + '\n',
        encoding='utf-8', newline='\r\n')          # the files are kept CRLF


# ---------------------------------------------------------------------
# The example.

T4 = X(0, (3, 0), (2, 1))       # t_4: positions 4 5 and 6 7
T6 = X(0, (2, 1), (1, 0))       # t_6: positions 6 7 and 8 9
T8 = X(0, (3, 1), (2, 1))       # t_8: positions 8 9 and 10 11
CX20 = X(0, (2, 1))
SPELL = {'T': CCX, 'tuTut': T8, 'bTb': T6, 'ftuTutf': T4, 'tct': CX20}

# G752 as the figure prints it: the step, the word after it cut into
# pieces, the move of the search that it belongs to, and a gloss.
START = ['T', 'tuTut', 'bTb', 'ftuTutf']
ROWS = [
    ('rwˢ 0 I3', 'tuTut tuTut T tuTut bTb ftuTutf', 1,
     r'insert $t_8\,t_8$'),
    ('bo 5 "" "TT"', 'tuTut T T tuTut T tuTut bTb ftuTutf', 1,
     r'insert $\CCX\,\CCX$'),
    ('rw 6 P46', 'tuTut T bTb ftuTutf', 1,
     r'delete $(\CCX\,t_8)^2$'),
    ('bo 5 "TbTb" "tct"', 'tuTut tct ftuTutf', 2,
     r'$\CCX\,t_6$ is a CNOT'),
    ('to 6 "" "tt"', 'tuTut t uu ct ftuTutf', 3,
     r'insert $\sigma_2\,\sigma_2$'),
    ('rw 7 comm-ex2-cx0', 'tuTut tucut ftuTutf', 3,
     r'$\sigma_2$ passes the CNOT'),
    ('fr 10 "ftu" "tu" "T" "dTd"', 'tuTut tucut tudTdut', 3,
     r'$\X_3$ moves inside'),
    ('hs 3 "uttu" ""', 'tuT cut tudTdut', 3, 'swaps cancel'),
    ('hs 4 "uttu" ""', 'tu TcdTd ut', 3, 'swaps cancel'),
    ('bo 2 "TcdTd" ""', 'tu ut', 3, 'three-wire identity'),
    ('hs 0 "tuut" ""', '', 3, 'swaps cancel'),
]


def tt(s):
    """Agda text in a typewriter cell."""
    for a, b in (('ˢ', r'\textsuperscript{s}'), ('ℓ', r'$\ell$'),
                 ('∷', r'$::$'), ('"', r'\textquotedbl{}'), ('-', r'\mbox{-}')):
        s = s.replace(a, b)
    return r'\texttt{%s}' % s


def table(name, start, rows):
    head = '%s = deriveℓ "%s" ""' % (name, ''.join(start))
    out = [r'\begin{tabular}[t]{@{}l@{\hspace{1.2em}}l@{\hspace{1.2em}}c@{\enspace}l@{}}',
           r'\multicolumn{4}{@{}l@{}}{%s}\\' % tt(name + ' : Eqn 4'),
           r'%s & %s & & $\CCX\;t_8\;t_6\;t_4$\\' % (tt(head), tt(r'\,'.join(start)))]
    move = 0
    for k, (s, word, mv, gloss) in enumerate(rows):
        if mv != move and move:
            out.append(r'\addlinespace[2pt]')
        cell = tt(r'\,'.join(word.split())) if word else r'$\varepsilon$'
        out.append(r'%s & %s & %s & %s\\' % (
            tt(r'\ \ %s %s' % ('(' if k == 0 else '∷', s)), cell,
            r'\textup{(%d)}' % mv if mv != move else '', gloss))
        move = mv
    out += [r'\addlinespace[2pt]',
            r'\multicolumn{4}{@{}l@{}}{%s}\\' % tt(r'\ \ ∷ [])'),
            r'\multicolumn{4}{@{}l@{}}{%s}' % tt(r'\ \ refl'),
            r'\end{tabular}']
    (OUT / 'deriv-steps.tex').write_text(
        '% Generated by draw_derivation.py.\n' + '\n'.join(out) + '\n',
        encoding='utf-8', newline='\r\n')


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

    # t_i = Omega_{i+1} Omega_i exchanges i, i + 1 and i + 2, i + 3.
    for i, t in ((4, T4), (6, T6), (8, T8)):
        p = perm([t])
        assert p == mul(omega(i + 1), omega(i)) == perm(D.OMEGA[i + 1] + D.OMEGA[i])
        assert [(a, b) for a, b in enumerate(p) if a < b] == [(i, i + 1), (i + 2, i + 3)]
    assert perm([CCX]) == perm([T4, T6, T8])
    for word, g in SPELL.items():
        assert perm(gates(word)) == perm([g]), word

    # The three moves of the search (search/gates.json, 'CCX').
    moves = [[CCX, T8, T6, T4], [T8, CCX, T6, T4], [T8, CX20, T4], []]
    for w in moves:
        assert perm(w) == IDENT
    assert perm([CCX, T8]) == perm([T8, CCX])            # (1), the lemma P46
    assert perm([CCX, T6]) == perm([CX20])               # (2)
    assert perm([T8, CX20, T4]) == IDENT                 # (3)

    # The generated derivations: every one replays, on strings.
    lemmas = read_lemmas()
    sides = dict(external())
    sides.update(lemmas)
    for name, (l, r, steps) in lemmas.items():
        w = l
        for s in steps:
            w = step(w, s, sides)
        assert w == r, name
    total = sum(len(steps) for _, _, steps in lemmas.values())
    assert (len(lemmas), total) == (788, 15607)

    # G752, the lemma of the figure, is in the source as printed, and
    # every word on the way is the identity on the sixteen states.
    l, r, steps = lemmas['G752']
    assert l == ''.join(START) and r == ''
    assert steps == [s for s, _, _, _ in ROWS]
    assert [SPELL[x] for x in START] == moves[0]
    w = l
    for s, word, _, _ in ROWS:
        w = step(w, s, sides)
        assert w == word.replace(' ', ''), s
        assert perm(gates(w)) == IDENT
    assert lemmas['I3'][:2] == ('tuTut' * 2, '')
    assert lemmas['P46'][:2] == ('TtuTut' * 2, '')
    assert sides['comm-ex2-cx0'] == ('uc', 'cu')
    # The eleven steps are the three moves: the words between them.
    assert [gates(x) for x in ('tuTutTbTbftuTutf', 'tuTuttctftuTutf')] == [
        gates('tuTut') + [LETTER['T']] + gates('bTbftuTutf'),
        gates('tuTut') + gates('tct') + gates('ftuTutf')]

    # The equation itself: G753 is CCX = t_4 t_6 t_8, and gate-CCX0
    # rewrites the three gates into cycles.
    assert lemmas['G753'][:2] == ('T', 'ftuTutf' + 'bTb' + 'tuTut')
    assert lemmas['G753'][2] == ['rwˢ 1 I3', 'rwˢ 6 I154', 'rwˢ 9 I103', 'rw 0 G752']
    l, r, steps = lemmas['gate-CCX0']
    assert steps == ['rw 0 G753', 'rwˢ 0 G764', 'rwˢ 32 G767', 'rwˢ 76 G770']
    spelled = {k: ''.join('abdfcegstuTU'[[X(0), X(1), X(2), X(3), LETTER['c'],
                                             LETTER['e'], LETTER['g'], SW(0), SW(1),
                                             SW(2), LETTER['T'], LETTER['U']].index(g)]
                          for g in D.OMEGA[k]) for k in range(14)}
    assert l == 'T' and r == ''.join(spelled[k] for k in (5, 4, 7, 6, 9, 8))
    for name, i, t in (('G764', 4, 'ftuTutf'), ('G767', 6, 'bTb'), ('G770', 8, 'tuTut')):
        assert lemmas[name][:2] == (spelled[i + 1] + spelled[i], t), name

    # The sizes that the text quotes.
    dep = closure('gate-CCX0', lemmas, set())
    size = (len(dep), sum(len(lemmas[x][2]) for x in dep))
    assert size == (119, 1498), size
    import json
    found = json.load(open(AGDA / 'gen' / 'search' / 'gates.json'))
    assert [len(found[k]['steps']) for k in ('CCX', 'D4', 'D6', 'D8')] == [3, 27, 26, 24]
    assert [s['kind'] for s in found['CCX']['steps']] == ['pair', 'narrow', 'narrow']

    write('deriv-move-0', moves[0], {1: 't_8', 2: 't_6', 3: 't_4'}, wires=True)
    write('deriv-move-1', moves[1], {0: 't_8', 2: 't_6', 3: 't_4'})
    write('deriv-move-2', moves[2], {0: 't_8', 2: 't_4'})
    write('deriv-move-3', moves[3])
    table('G752', START, ROWS)
    print('PASS: the positions, t_4 t_6 t_8, the three moves, %d derivations of' % len(lemmas))
    print('      %d steps replayed, G752 as printed, gate-CCX0 uses %d of them in %d steps'
          % (total, size[0], size[1]))
    print('Wrote deriv-move-0 .. deriv-move-3, deriv-steps')


if __name__ == '__main__':
    main()
