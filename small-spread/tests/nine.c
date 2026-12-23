// Exhaustive check over all rank-3 signotopes (covers every point set in general position, sorted by x):
// does every 2-colouring of n points contain an empty monochromatic triangle?  n=8 (expect: no), n=9 (expect: yes).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
#define MX 9
static int NMAX, part, parts; static u64 cntr=0;
static unsigned U[MX+1][MX][MX];      // U[c][a]: bitmask of b (a<b<c) with chi(a,b,c)=+
static unsigned R[MX+1][MX];          // R[c][a] as above
static u64 V[MX][MX][MX][4];          // colourings (point 0 fixed) in which triple is monochromatic
static u64 leaves=0, bad=0, badcol=0;
typedef struct {u64 w[4];} vec;
static int popc(u64 x){int c=0;while(x){x&=x-1;c++;}return c;}
static void add(int c, vec cov);
static void done(int c, vec cov){            // all chi(a,b,c) fixed: update cover vector with empty triangles (a,b,c)
    for(int a=0;a<c;a++) for(int b=a+1;b<c;b++){
        unsigned mid=((1u<<b)-1)&~((2u<<a)-1);           // a<d<b
        unsigned hi =((1u<<c)-1)&~((2u<<b)-1);           // b<d<c
        // a<d<b: inside iff chi(a,d,b)!=chi(a,d,c);  b<d<c: inside iff chi(a,d,c)!=chi(b,d,c)
        if(((R[b][a]^R[c][a])&mid) | ((R[c][a]^R[c][b])&hi)) continue;
        for(int i=0;i<4;i++) cov.w[i]|=V[a][b][c][i];
    }
    if(c+1==NMAX){
        leaves++;
        int words = 1<<(NMAX-1-6); u64 miss=0; int k=0;
        for(int i=0;i<words;i++){ miss|=~cov.w[i]; k+=popc(~cov.w[i]); }
        if(miss){bad++; badcol+=k;}
        return;
    }
    add(c+1,cov);
}
static int pa[64],pb[64];
// enumerate chi(a,b,c) for pairs a<b<c in lexicographic order; for each triple a<b<d<c: chi(abd),chi(abc),chi(adc),chi(bdc) has at most one sign change
static void rec(int c,int a,int b,vec cov){
    if(a==c-1){ done(c,cov); return; }
    int na=a, nb=b+1; if(nb==c){ na=a+1; nb=na+1; }
    if(na==c-1 && 0) return;
    for(int s=0;s<2;s++){
        if(s) R[c][a]|=1u<<b; else R[c][a]&=~(1u<<b);
        int ok=1;
        // this pair (a,b) is the LAST decided pair of triples (x,a,b), x<a : check chi(x,a,b),chi(x,a,c),chi(x,b,c),chi(a,b,c)
        for(int x=0;x<a;x++){
            int s1=(R[b][x]>>a)&1, s2=(R[c][x]>>a)&1, s3=(R[c][x]>>b)&1;
            if((s1!=s2)+(s2!=s3)+(s3!=s)>1){ok=0;break;}
        }
        if(ok) rec(c,na,(na==c-1)?0:nb,cov);
    }
}
static void add(int c,vec cov){
    if(c==6 && NMAX>7){ if((int)(cntr++%parts)!=part) return; }
    for(int a=0;a<c;a++) R[c][a]=0;
    rec(c,0,1,cov);
}
int main(int argc,char**argv){
    NMAX=atoi(argv[1]); part=atoi(argv[2]); parts=atoi(argv[3]);
    for(int a=0;a<NMAX;a++)for(int b=a+1;b<NMAX;b++)for(int c=b+1;c<NMAX;c++)
        for(int m=0;m<(1<<(NMAX-1));m++){ int col=m<<1; int x=(col>>a)&1,y=(col>>b)&1,z=(col>>c)&1; if(x==y&&y==z) V[a][b][c][m>>6]|=1ull<<(m&63); }
    vec z; memset(&z,0,sizeof z);
    R[1][0]=0; 
    add(2,z);
    printf("%llu %llu %llu\n",(unsigned long long)leaves,(unsigned long long)bad,(unsigned long long)badcol);
    return 0;
}
