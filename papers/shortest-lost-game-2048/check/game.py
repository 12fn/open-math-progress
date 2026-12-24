"""The rules, and nothing else. Tiles are written 1, 2, 3, ... for 2, 4, 8, ...; 0 is an empty cell.
A move is (row, column, slide): drop a 1 into the empty cell, then slide L, R, U or D. The last move of a lost game has the slide ''.
Rows are counted from the top and columns from the left, both from 0."""

def slide_line(line):
    """Slide towards index 0. Equal neighbours merge, beginning at the wall, and no tile merges twice."""
    tiles, out, i = [t for t in line if t], [], 0
    while i < len(tiles):
        if i + 1 < len(tiles) and tiles[i] == tiles[i + 1]:
            out.append(tiles[i] + 1)
            i += 2
        else:
            out.append(tiles[i])
            i += 1
    return out + [0] * (len(line) - len(out))

def slide(board, d):
    rows = [list(r) for r in (zip(*board) if d in 'UD' else board)]
    rows = [slide_line(r[::-1])[::-1] if d in 'RD' else slide_line(r) for r in rows]
    return [list(r) for r in zip(*rows)] if d in 'UD' else rows

def lost(board):
    """No slide changes the board."""
    return all(slide(board, d) == board for d in 'LRUD')

def play(m, n, moves):
    """Yields the board after each move. Every rule is checked."""
    board = [[0] * n for _ in range(m)]
    for k, (r, c, d) in enumerate(moves):
        if not (0 <= r < m and 0 <= c < n and board[r][c] == 0):
            raise ValueError(f'move {k + 1}: cell ({r},{c}) is not empty')
        board = [list(row) for row in board]
        board[r][c] = 1
        if d:
            new = slide(board, d)
            if new == board:
                raise ValueError(f'move {k + 1}: slide {d} changes nothing')
            board = new
        elif k != len(moves) - 1:
            raise ValueError(f'move {k + 1}: slide missing')
        yield board

def text(board):
    return '/'.join(''.join('.123456789'[t] for t in row) for row in board)

def parse(moves):
    """'(0,2)D (3,0)L ... (4,4)' -> list of moves"""
    out = []
    for w in moves.split():
        cell, d = w[1:].split(')')
        r, c = cell.split(',')
        out.append((int(r), int(c), d))
    return out
