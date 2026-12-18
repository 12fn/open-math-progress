# shared helpers for the Lean data generators
def bits(v):
    """heap index (root 1, children 2v, 2v+1) -> Lean literal of the path from the root (false = left)"""
    b = bin(v)[3:]
    return "[" + ",".join("true" if ch == "1" else "false" for ch in b) + "]"
def moves(ms):
    return "[" + ", ".join(f"({bits(u)},{bits(v)})" for u, v in ms) + "]"
