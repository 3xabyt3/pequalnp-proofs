// simulated annealing for one-NOT circuits in the grid model (rows x cols one-hot promise)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
typedef uint64_t W;
static int R,Cn,G,NI,MAXNOT; static W F,FULL; static W in[16];
typedef struct{int op,a,b;} gate; // op 0 and,1 or,2 not
static uint64_t s=88172645463325252ULL; static inline uint64_t rnd(){ s^=s<<13; s^=s>>7; s^=s<<17; return s; }
static int eval(gate*g,W*w){ for(int i=0;i<NI;i++) w[i]=in[i]; int nots=0;
  for(int k=0;k<G;k++){ W a=w[g[k].a],b=w[g[k].b]; if(g[k].op==0) w[NI+k]=a&b; else if(g[k].op==1) w[NI+k]=a|b; else {w[NI+k]=(~a)&FULL; nots++;} }
  if(nots>MAXNOT) return 1000; 
  // use reachability: penalise nothing; error of last gate
  return __builtin_popcountll(w[NI+G-1]^F); }
int main(int argc,char**argv){ R=atoi(argv[1]); Cn=atoi(argv[2]); F=strtoull(argv[3],0,10); G=atoi(argv[4]); MAXNOT=atoi(argv[5]); double secs=atof(argv[6]); s^=strtoull(argv[7],0,10)*0x9E3779B97F4A7C15ULL; for(int i=0;i<10;i++) rnd();
  NI=R+Cn; FULL=(R*Cn==64)?~0ULL:((1ULL<<(R*Cn))-1);
  for(int i=0;i<R;i++){ in[i]=0; for(int j=0;j<Cn;j++) in[i]|=1ULL<<(Cn*i+j);} for(int j=0;j<Cn;j++){ in[R+j]=0; for(int i=0;i<R;i++) in[R+j]|=1ULL<<(Cn*i+j);} 
  gate g[32],best[32]; W w[64]; clock_t t0=clock(); int gbest=1000; long iters=0, restarts=0;
  while((double)(clock()-t0)/CLOCKS_PER_SEC<secs){ restarts++;
    for(int k=0;k<G;k++){ g[k].op=rnd()%2; g[k].a=rnd()%(NI+k); g[k].b=rnd()%(NI+k);} 
    int e=eval(g,w); double T=1.2; 
    for(long it=0; it<3000000; it++){ iters++; T=1.2*(1.0-(double)it/3000000)+0.05;
      int k=rnd()%G; gate old=g[k]; int m=rnd()%4;
      if(m==0) g[k].a=rnd()%(NI+k); else if(m==1) g[k].b=rnd()%(NI+k); else if(m==2) g[k].op=rnd()%3; else { g[k].op=rnd()%3; g[k].a=rnd()%(NI+k); g[k].b=rnd()%(NI+k);} 
      int e2=eval(g,w);
      if(e2<=e || (e2<1000 && (double)(rnd()%1000000)/1e6 < exp((e-e2)/T))) { e=e2; if(e<gbest){gbest=e; for(int i=0;i<G;i++) best[i]=g[i]; if(e==0) goto done;} } else g[k]=old; }
  }
  done: printf("G=%d maxnot=%d best_err=%d restarts=%ld iters=%ld time=%.1f\n",G,MAXNOT,gbest,restarts,iters,(double)(clock()-t0)/CLOCKS_PER_SEC);
  if(gbest==0){ for(int k=0;k<G;k++) printf("%d:%s(%d,%d) ",NI+k,best[k].op==0?"AND":best[k].op==1?"OR":"NOT",best[k].a,best[k].b); printf("\n"); }
}
