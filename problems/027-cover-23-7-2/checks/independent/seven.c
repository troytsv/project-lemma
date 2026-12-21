/* C11. A row is a point. Bit i says that block i contains it. */
/* The optional Windows build with Lean's bundled Clang lacks a C header tree. */
#ifdef DECLARE_C_RUNTIME
extern int printf(const char*,...);
extern int scanf(const char*,...);
extern int atoi(const char*);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
#define C 16384u
typedef unsigned U;
typedef unsigned long long N;
typedef struct { U mask, one, two; int spare; } Low;
/* At most 1001 possible four-subsets off the centre, at each depth. */
static Low choices[18][1100];
static U rows[24], size[32768];
static int degree[15],d;
static N nodes[24],budget,seen;
static int first,last,dump;
static void add(U x,int v) {
    while (x) {degree[__builtin_ctz(x)]+=v; x&=x-1;}
}
static U blocked(U x) {
    U z=0;
    while(x) {if(degree[__builtin_ctz(x)]==d)z|=x&-x;x&=x-1;}
    return z;
}
static int viable(U one,U two,U full,U free2){
    return !(one&full) && !(two&~free2);
}
static Low seed(U x,int n){
    Low u={x,0,0,2};
    for(int i=0;i<n;i++){
        int hits=(int)size[x&rows[i]];
        if(hits==0 || hits>u.spare+1){u.spare=-1;break;}
        if(hits==2)u.one|=1u<<i;
        if(hits==3)u.two|=1u<<i;
        u.spare-=hits-1;
    }
    return u;
}

/* All later points are on at least five labels. A mask can recur. */
static U types[14][32768];
static N trials[24],starts[24],limit=5000000;
static int f;
static void complete(int left,int nt,int surplus,U full,U free2) {
    if(++trials[f]>limit){printf("completion budget\n");exit(4);}
    if(!left) {
        printf("COVER");for(int k=0;k<23;k++)printf(" %u",rows[k]);printf("\n");
        exit(10);
    }
    U *src=types[left],*dst=types[left-1],need=0,banned=0;
    int counts[15]={0},nc=0,min=1000;
    for(int i=0;i<15;i++){
        if(7-degree[i]>left)return;
        if(degree[i]==7)banned|=1u<<i;
        if(7-degree[i]==left)need|=1u<<i;
    }
    for(int j=0;j<nt;j++){
        U x=src[j];
        if((x&banned) || (x&need)!=need || (int)size[x]>5+surplus)continue;
        int e=0,ok=1;
        for(int k=0;k<f;k++){
            int r=(int)size[x&rows[k]]-1;
            if(r<0 || r>2 || (r && (full>>k&1)) || (r==2 && !(free2>>k&1))){ok=0;break;}
            e+=r;
        }
        if(!ok)continue;
        if(e<min)min=e;
        src[nc++]=x;
        for(U y=x;y;y&=y-1)counts[__builtin_ctz(y)]++;
    }
    int spare=f-(int)size[full]+(int)size[free2];
    if(!nc || min*left>spare)return;
    /* Use the first surviving row through the sparsest required label. */
    int i=-1;
    for(int l=0;l<15;l++)if(degree[l]!=7 &&
      (i<0 || counts[l]*(7-degree[i]) < counts[i]*(7-degree[l]))) i=l;
    if(i<0)return;
    U pivot=1u<<i;
    for(int j=0;j<nc;j++)if(src[j]&pivot){
        U x=src[j],ff=full,tt=free2;
        for(int k=0;k<f;k++){
            int r=(int)size[x&rows[k]]-1;
            if(r==0)continue;
            if(r==2 || !(free2>>k&1))ff|=1u<<k;
            tt&=~(1u<<k);
        }
        int count=0;
        for(int k=0;k<nc;k++)if((src[k]&x) && (k>=j || !(src[k]&pivot)))dst[count++]=src[k];
        add(x,1); rows[23-left]=x;
        complete(left-1,count,surplus+5-(int)size[x],ff,tt);
        add(x,-1);
    }
}
static U bysize[32768];static int end[16];
static void screen(int n,U full,U free2){
    if(n>=16){printf("unexpected length\n");exit(9);}
    f=n;starts[n]++;
    if(dump){printf("LOW");for(int i=0;i<n;i++)printf(" %u",rows[i]);printf("\n");}
    int nt=end[n-5];
    for(int k=0;k<nt;k++)types[23-n][k]=bysize[k];
    complete(23-n,nt,n-10,full,free2);
}

/* Rows outside the centre decrease strictly. Identical adjacent columns permit a swap. */
static void visit(int n,int nt,U twins,U full,U free2){
    if(++seen>budget){printf("NODE LIMIT at %llu\n",seen);exit(3);}
    nodes[n]++;
    if(n>=10)screen(n,full,free2);
    Low *src=choices[n],*dst=choices[n+1];
    for(int j=0;j<nt;j++){
        Low a=src[j]; U x=a.mask;
        if(x&twins&~(x>>1))continue;
        U f=full | a.two | (a.one & ~free2) | ((a.spare==0)<<n);
        U t=(free2 & ~(a.one | a.two)) | ((a.spare==2)<<n);
        rows[n]=x; add(x,1);
        U no=blocked(x);
        int count=0;
        for(int k=j+1;k<nt;k++){
            Low b=src[k];
            if((b.mask&no) || !viable(b.one,b.two,f,t)) continue;
            int r=(int)size[b.mask&x]-1;
            if(r<0 || r>b.spare || r>a.spare)continue;
            b.spare-=r;
            if(r==1)b.one|=1u<<n;
            if(r==2)b.two|=1u<<n;
            dst[count++]=b;
        }
        if(n+1>=10 || n+1+count>=10)
            visit(n+1,count,twins&~(x^(x>>1)),f,t);
        add(x,-1);
    }
}
static void root(int id,const char* name){
    U twins=8191,full=0,free2=0;
    for(int i=0;i<24;i++)nodes[i]=0;
    for(int i=0;i<15;i++)degree[i]=0;
    for(int i=0;i<d;i++){
        U x=rows[i];
        twins&=~(x^(x>>1));add(x,1);
        int avail=2;
        for(int j=0;j<d;j++)if(j!=i)avail-=size[x&rows[j]]-1;
        if(avail==0)full|=1u<<i;
        if(avail==2)free2|=1u<<i;
    }
    U no=blocked(C-1);
    int nt=0;
    for(U x=C-1;x;x--)if(size[x]==4 && !(x&no)){
        Low a=seed(x,d);
        if(a.spare>=0 && viable(a.one,a.two,full,free2))choices[d][nt++]=a;
    }
    visit(d,nt,twins,full,free2);
    printf("%d %s %d",id,name,nt);
    for(int j=4;j<=15;j++)printf(" %llu",nodes[j]);
    printf("\n");
}
int main(int argc,char**argv){
    if(argc!=4 && argc!=5)return 1;
    dump=(argc==5);
    first=atoi(argv[1]);last=atoi(argv[2]);budget=(N)atoi(argv[3]);
    for(U i=1;i<32768;i++)size[i]=1+size[i&(i-1)];
    int count=0;
    for(int r=5;r<=15;r++){for(U i=1;i<32768;i++)if(size[i]==(U)r)bysize[count++]=i;end[r]=count;}
    int id,done=0;char name[80];
    while(scanf("%d %79s %d",&id,name,&d)==3){
        if(d<4||d>7)return 2;
        for(int j=0;j<d;j++)if(scanf("%u",rows+j)!=1 ||
            rows[j]>=32768 || !(rows[j]&C) || size[rows[j]]!=4)return 2;
        if(id>=first && id<=last){root(id,name);done++;}
    }
    for(int i=10;i<=15;i++)printf("q %d starts=%llu calls=%llu\n",i,starts[i],trials[i]);
    return done==last-first+1?0:2;
}
