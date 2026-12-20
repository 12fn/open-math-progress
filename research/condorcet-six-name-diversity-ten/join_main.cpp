// Alternative verification. Append this driver to the part of base/search.cpp
// before main. Start from the checked local relation and join all deletions.
int main() {
    for (int c=2;c<10;++c)
        for (int b=1;b<c;++b)
            for (int a=0;a<b;++a)
                triples.push_back({a,b,c});
    string s;
    int score;
    while (cin >> s >> score) {
        if (s.size()!=20 || s.find_first_not_of("012345")!=string::npos ||
            score<39 || score>45) return 1;
        out.push_back(s);
    }
    if (!cin.eof() || out.size()!=175160) return 1;
    for (int n=7;n<=10;++n) {
        vector<string> prev;
        out.swap(prev);
        grow(prev,n);
        cerr << "Join on " << n << " names = " << out.size() << '\n';
    }
    sort(out.begin(),out.end());
    for (auto& w:out) cout << w << '\n';
    return cout ? 0 : 1;
}
