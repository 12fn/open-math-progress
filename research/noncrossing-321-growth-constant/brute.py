"""Generate doubled words letter by letter, pruning only actual forbidden subsequences."""
def brute(n,found=None):
    left=[2]*n
    word=[]
    def rec():
        if len(word)==2*n:
            if found is not None:
                found.add(tuple(word))
            return 1
        count=0
        for x,m in enumerate(left):
            if not m: continue
            # Strict 321 ending in x.
            if any(y>z>x for j,z in enumerate(word) if z>x for y in word[:j]):
                continue
            if m==1:
                j=word.index(x)
                # y x y x ending at this copy of x.
                if any(y in word[j+1:] for y in word[:j]):
                    continue
            word.append(x)
            left[x]-=1
            count+=rec()
            left[x]+=1
            word.pop()
        return count
    return rec()

if __name__=='__main__':
    for n in range(7):
        print(n,brute(n))
