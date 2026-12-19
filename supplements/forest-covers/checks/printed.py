"""Compare the numerical tables in the TeX source with the executed checks.
Javi Lopez with OpenAI Codex (GPT-6). MIT. Python 3.10+.
"""
from pathlib import Path
import re
import sys


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def check_tables(tex, report):
    def row(prefix):
        matches = [line for line in tex.splitlines() if line.startswith(prefix + ' &')]
        if prefix in ('T', 'U', 'H', 'N', 'O'):
            matches = [z for z in matches if z.split('&')[1].strip().isdigit()]
        require(len(matches) == 1, 'unique row ' + prefix)
        return [v.strip().replace(',', '').replace(r'\,', '')
                for v in matches[0].removesuffix('\\\\').split('&')[1:]]

    def numbers(prefix):
        matches = [line for line in report if line.startswith(prefix)]
        require(len(matches) == 1, 'unique check ' + prefix)
        return re.findall(r'\d+', matches[0][len(prefix):])

    for item, name in [('A common endpoint', 'end'), ('Two or more common edges', 'several'),
                       ('A terminal edge of a long path shared', 'terminal'),
                       ('An edge shared by short paths', 'short'),
                       ('Wrong short orientation or omission', 'marked')]:
        counts = [line.split()[0] for line in report if line.endswith('sibling pairs, ' + name)]
        require(len(counts) == 1 and row(item) == counts * 2, 'overlap ' + name)
    for k, s in zip('PQCD', numbers('Short paths P Q C D'), strict=True):
        require(row(k)[-1] == s, 'short piece ' + k)
    for k in 'TUHNO':
        require(row(k) == numbers('Long paths ' + k + ' pieces '), 'long piece ' + k)
    header = [cell.strip('$') for cell in row('$j/i$')]
    require(header == '1/0 1/1 1/2 2/0 2/1 2/2 3/1 3/2'.split(), 'graph headers')
    for n in (5, 6, 7):
        line, = [x for x in report if x.startswith(f'Order {n},')]
        cells = dict(re.findall(r'(\d+/\d+)=(\d+)', line))
        require(cells and cells.keys() <= set(header), 'graph keys')
        require(row(f'$K_{n}$ case') == [cells.get(z, '') for z in header], 'graph ' + str(n))


def main():
    report = Path(sys.argv[1]).read_text(encoding='ascii').splitlines()
    tex = Path('paper.tex').read_text(encoding='utf-8')
    check_tables(tex, report)
    for original, wrong, message in [
            ('$K_7$ case & 2 & 2 & &', '$K_7$ case & 2 & 2 & 2 &', 'graph 7'),
            ('27,005', '27,006', 'long piece T'),
            ('A common endpoint & 274', 'A common endpoint & 273', 'overlap end')]:
        require(tex.count(original) == 1, 'unique control')
        try:
            check_tables(tex.replace(original, wrong), report)
        except ValueError as exc:
            require(str(exc) == message, 'control failure mode')
        else:
            raise ValueError('incorrect table accepted')
    print('Printed counts in four tables agree. Three altered tables rejected.')


if __name__ == '__main__':
    main()
