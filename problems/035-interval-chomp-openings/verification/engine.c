/* Experimental interval Chomp solver. Root x is the loss predicate at
   first missing point x, on bits x+d for positive gaps d. An optional text
   export gives a plain Boolean diagram for independent substitution. */
#ifdef CHOMP_NO_HEADERS
typedef unsigned int uint32_t;
typedef long clock_t;
#define CLOCKS_PER_SEC 1000
extern int printf(const char*,...);
extern int atoi(const char*);
extern void exit(int);
extern void *calloc(__SIZE_TYPE__,__SIZE_TYPE__);
extern void *memset(void*,int,__SIZE_TYPE__);
extern int memcmp(const void*,const void*,__SIZE_TYPE__);
extern clock_t clock(void);
#else
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#endif
#define LEVEL 24
#define SPACE (1u<<LEVEL)
#define HASH (2*SPACE)
#define MEMO (SPACE/2)
#define BOUND 40000
#define VAR 2048
typedef uint32_t Id;
typedef struct { Id d,l,h; } Node;
typedef struct { Id a,b,res; } Cache;

static int a,c,g,n,x,win,stop,verbose;
static int valid[VAR],next[VAR];
static Node *nodes;
static Cache *cache;
static Id *table,*moved,roots[BOUND],nn,peak;
static unsigned rounds;
static clock_t start;
static void fail(const char *why){
    printf("limit %d %d %d %s %u\n",a,c,x,why,nn);
    exit(2);
}
static inline Id hash(Id v){
    v^=v>>16; v*=0x7feb352d; v^=v>>15;
    return v;
}
static inline Id slot(Id j,Id l,Id h){
    return hash(j*354237721u+l*417217u+h)&(HASH-1);
}
static inline Id node(Id j, Id l, Id h){
    if(l==h)return l;
    Id i=slot(j,l,h),z;
    while((z=table[i])){
        Node v=nodes[z];
        if(v.d==j&&v.l==l&&v.h==h)return z;
        i=(i+1)&(HASH-1);
    }
    if(nn==SPACE)fail("nodes");
    if((nn&65535)==0 && clock()-start>stop)fail("time");
    nodes[nn]=(Node){j,l,h};
    table[i]=nn;return nn++;
}
static void sweep(void){
    if(nn>peak)peak=nn;
    memset(moved,0,nn*sizeof(Id));
    for(int i=a;i<=x;i++)moved[roots[i]]=1;
    for(Id u=nn-1;u>1;--u)if(moved[u])
        moved[nodes[u].l]=moved[nodes[u].h]=1;
    memset(table,0,HASH*sizeof(Id));
    memset(cache,0,MEMO*sizeof(Cache));
    Id old=nn;
    moved[0]=0;moved[1]=1;nn=2;
    for(Id u=2;u<old;++u)if(moved[u]){
        Node v=nodes[u];moved[u]=node(v.d,moved[v.l],moved[v.h]);
    }
    for(int i=a;i<=x;i++)roots[i]=moved[roots[i]];
    rounds++;
}
static inline Cache *entry(Id u, Id v){
    return cache+(hash(u*999979u+v*408583u)&(MEMO-1));
}
static Id add(Id u, Id v){
    if(u==v||!v||u==1)return u;
    if(!u||v==1)return v;
    if(v<u){Id z=u;u=v;v=z;}
    Cache *q=entry(u,v);
    if(q->a==u&&q->b==v)return q->res;
    Node p=nodes[u],r=nodes[v];
    Id j=p.d<r.d?p.d:r.d;
    Id z=node(j,add(p.d==j?p.l:u,r.d==j?r.l:v),add(p.d==j?p.h:u,r.d==j?r.h:v));
    *q=(Cache){u,v,z};
    return z;
}
/* Earlier move x-t. Set offsets below t present and offset t absent.
   An old gap variable above t can survive iff its new offset is a gap.
   Old variables only occur at semigroup elements. */
static Id pull(Id u,int t){
    if(u<=1)return u;
    Id key=SPACE+t;
    Cache *q=entry(u,key);
    if(q->a==u&&q->b==key)return q->res;
    Node p=nodes[u];int i=(int)p.d-t;
    Id z=i<0?pull(p.h,t):(!valid[i]?pull(p.l,t):node(i,pull(p.l,t),pull(p.h,t)));
    *q=(Cache){u,key,z};
    return z;
}
static int inS(int v){
    if(g==2*a-1)return (v>=a&&v<=2*a-c)||v>=2*a;
    return v>0 && v%a<=(a-c)*(v/a);
}
static Id erase(Id u,int d){
    if(u<=1||d>g-a)return u;
    Node p=nodes[u];
    if(g==2*a-1&&(int)p.d>d+2*a-c)return u;
    Id key=2*SPACE+d;
    Cache *q=entry(u,key);
    if(q->a==u&&q->b==key)return q->res;
    Id z=inS((int)p.d-d)?erase(p.l,d):node(p.d,erase(p.l,d),erase(p.h,d));
    *q=(Cache){u,key,z};
    return z;
}
/* At d, recursing with the bit absent supplies the losing predicate
   for the child when d is present and played. Clear all its successors. */
static Id solve(int d,Id u){
    if(u==1)return 0;
    if(!d){if(u)fail("unread");return 1;}
    Id key=3*SPACE+(x<=g?x:0)*VAR+d;
    Cache *q=entry(u,key);
    if(q->a==u&&q->b==key)return q->res;
    Node p=nodes[u];
    if((int)p.d<d)fail("order");
    Id low=solve(next[d],(int)p.d==d?p.l:u);
    Id high=solve(next[d],add((int)p.d==d?p.h:u,erase(low,d)));
    Id z=node(d,low,high);
    *q=(Cache){u,key,z};
    return z;
}
static Id illegal(int *head){
    int pos=0;
    Id bad=0;
    for(int d=g;d>0;--d)if(valid[d]&&inS(x+d)){
        next[d]=pos;pos=d;
        Id k=0;
        for(int j=g;j>=a+d;--j)if(valid[j]&&inS(x+j)&&inS(j-d))
            k=node(j,k,1);
        if(k)bad=add(bad,node(d,k,0));
    }
    *head=pos;
    return bad;
}
static void dump(void){
    sweep();
    printf("dag %u %d\n",nn,x);
    for(Id u=2;u<nn;++u)printf("%u %u %u\n",nodes[u].d,nodes[u].l,nodes[u].h);
    for(int i=a;i<=x;i++)printf("%u ",roots[i]);
    printf("\n");
}
int main(int argc,char **argv){
    if(argc<5)return 3;
    a=atoi(argv[1]);c=atoi(argv[2]);n=atoi(argv[3]);stop=atoi(argv[4]);
    verbose=argc>5?atoi(argv[5]):0;
    if(c<2||a<=c||a>=VAR/2||n>=BOUND||n<a||stop<1||stop>3600)return 3;
    stop*=CLOCKS_PER_SEC;
    g=a*((a-2)/(a-c)+1)-1;
    if(g>=VAR)return 3;
    start=clock();
    table=calloc(HASH,sizeof(Id));moved=calloc(SPACE,sizeof(Id));
    cache=calloc(MEMO,sizeof(Cache));nodes=calloc(SPACE,sizeof(Node));
    if(!table||!moved||!cache||!nodes)fail("memory");
    nn=2;
    nodes[0].d=nodes[1].d=g+1;
    for(int d=1;d<=g;d++)valid[d]=!inS(d);
    int done=0;
    for(x=a;x<=n;x++)if(inS(x)){
        if(clock()-start>stop)fail("time");
        int head=0;
        Id bad=illegal(&head);
        int quiet=x>2*g;
        for(int d=1;d<=g && x-d>=a;++d){
            Id u=roots[x-d];
            if(!u)continue;
            if(quiet){
                while(nodes[u].d<(Id)d)u=nodes[u].h;
                if(u)quiet=0;
            }
            bad=add(bad,pull(roots[x-d],d));
        }
        if(quiet)printf("cut %d\n",x);
        Id r=roots[x]=solve(head,bad);
        while(r>1)r=nodes[r].h;
        if(r){
            if(!win)win=x;
            printf("win %d\n",x);
        }
        if(win && (verbose==1||x>=win+g)){done=1;break;}
        if(!win && x>=2*g+1){
            for(int y=g+1;y<=x-g;y++)
                if(roots[y]==roots[x-g+1]&&!memcmp(roots+y,roots+x-g+1,g*sizeof(Id))){
                    printf("repeat %d %d\n",y,x-g+1);done=1;break;
                }
            if(done)break;
        }
        if(nn>SPACE/2)sweep();
    }
    if(x>n)x=n;
    if(verbose)dump();
    if(nn>peak)peak=nn;
    printf("end %d %d %d %s %u %u %.3f\n",a,c,x,done?"decided":"partial",peak,rounds,(clock()-start)/(double)CLOCKS_PER_SEC);
    return 0;
}
