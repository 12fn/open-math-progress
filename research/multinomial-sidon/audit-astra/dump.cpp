#define SIDON_CHECKER_LIBRARY
#include "replay/check_upper.cpp"
int main(int argc,char **argv) {
    if(argc!=2) return 1;
    for(auto x:universe(stoi(argv[1]))) cout << x << '\n';
}
