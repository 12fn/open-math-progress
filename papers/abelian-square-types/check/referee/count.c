/* The AI referee's count of all types and occurrences. Argument: a file with the word. */
#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){FILE*f=fopen(v[1],"r");int n=0,ch;int*S=calloc(400000,4);while((ch=fgetc(f))!=EOF){S[n+1]=S[n]+(ch=='1');n++;}
int*l=calloc(n+1,4);long t=0,o=0;for(int h=1;2*h<=n;h++)for(int i=0;i+2*h<=n;i++){int a=S[i+h]-S[i];if(S[i+2*h]-S[i+h]==a){o++;if(l[a]!=h){l[a]=h;t++;}}}
printf("n %d types %ld occ %ld\n",n,t,o);}
