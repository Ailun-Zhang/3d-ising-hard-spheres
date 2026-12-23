/* Cluster simulation in continuous imaginary time (H. Rieger, N. Kawashima, Eur. Phys. J. B 9, 233 (1999)) of
 *
 *   H = -J sum_<ij> Z_i Z_j - g sum_i X_i     on the L x L square lattice, inverse temperature beta, J = 1,
 *
 * periodic, or antiperiodic in x (last argument 1).  Output: one line per block of 200 sweeps with the block number and the averages of
 *   largest cluster W/(beta N);  W^2/(beta N);  sum over clusters W_c^2/(beta N);  |M|/(beta N);  M^2/(beta N);
 *   sum |W_c(k)|^2/(beta N) at the smallest momentum in space (mean of x and y) and in imaginary time;  number of spin flips n, <n> = g beta N <X>.
 *
 * Build: gcc -O3 -march=native tfim.c -o tfim -lm          Usage: tfim L beta g seconds seed antiperiodic
 * Analysis: amplitudes.py.  Runs used: L = 16, beta = 16/3, g = 1.25 ... 3.3, both boundaries, 14 to 26 s; L = 12, 16, 24, 32 with beta = L/3, g = 1.25 ... 2.9, 25 to 300 s.
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>
#include <stdint.h>
static uint64_t s[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nxt(void){uint64_t r=rotl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rotl(s[3],45);return r;}
static inline double rnd(void){return ((nxt()>>11)+0.5)*(1.0/9007199254740992.0);}
static void seedr(uint64_t x){for(int i=0;i<4;i++){x+=0x9e3779b97f4a7c15ULL;uint64_t z=x;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;s[i]=z^(z>>31);}}
#define MAXC 512
int L,N; double beta,g;
double *T; int *nc; signed char *S;  /* cuts per site: T[i*MAXC+k] start of segment k; S spin of segment k; nc number of cuts (0: whole circle, S[0]) */
int *off; int *par; double *len;
static int find(int a){while(par[a]!=a){par[a]=par[par[a]];a=par[a];}return a;}
static inline void uni(int a,int b){a=find(a);b=find(b);if(a!=b){if(a<b)par[b]=a;else par[a]=b;}}
static int addcuts(int i){ /* add Poisson cuts of density g, keep order */
  static double tn[MAXC]; static signed char sn[MAXC];
  double *t=T+i*(long)MAXC; signed char *sp=S+i*(long)MAXC; int n=nc[i];
  int m=0,k=0; double x=-log(rnd())/g; signed char cur=(n>0)?sp[n-1]:sp[0];
  while(1){ double tk=(k<n)?t[k]:beta+1; if(x<tk){ if(x>=beta)break; tn[m]=x; sn[m]=cur; m++; x+=-log(rnd())/g; }
            else { if(k>=n)break; cur=sp[k]; tn[m]=tk; sn[m]=cur; m++; k++; } if(m>=MAXC-1){fprintf(stderr,"MAXC\n");exit(1);} }
  while(k<n){cur=sp[k];tn[m]=t[k];sn[m]=cur;m++;k++;}
  if(m==0){ sn[0]=cur; }
  memcpy(t,tn,m*sizeof(double)); memcpy(sp,sn,(m>0?m:1)); nc[i]=m; return m; }
int main(int c,char**v){
  L=atoi(v[1]);beta=atof(v[2]);g=atof(v[3]);double secs=atof(v[4]);int ap=(c>6)?atoi(v[6]):0;seedr(strtoull(v[5],0,10)*7919ULL+13);
  N=L*L;T=malloc(sizeof(double)*N*(long)MAXC);S=malloc(N*(long)MAXC);nc=calloc(N,sizeof(int));off=malloc((N+1)*sizeof(int));
  long cap=(long)N*MAXC; par=malloc(cap*sizeof(int));len=malloc(cap*sizeof(double));
  double *cx=malloc(cap*sizeof(double)),*sx=malloc(cap*sizeof(double)),*cy=malloc(cap*sizeof(double)),*sy=malloc(cap*sizeof(double)),*ct=malloc(cap*sizeof(double)),*st=malloc(cap*sizeof(double));
  signed char *fl=malloc(cap);
  for(int i=0;i<N;i++)S[i*(long)MAXC]=1;
  double k1=2*M_PI/L,w1=2*M_PI/beta; double *C=malloc(L*sizeof(double)),*Sn=malloc(L*sizeof(double)); for(int x=0;x<L;x++){C[x]=cos(k1*x);Sn[x]=sin(k1*x);}
  time_t t0=time(0); long sweep=0; int nb=0; long inb=0; double acc[8]={0};long nk=0; long therm=300; double bV=beta*N;
  /* output: one line per block of blk sweeps */
  int blk=200;
  while(1){
    int tot=0; for(int i=0;i<N;i++){int m=addcuts(i);off[i]=tot;tot+=(m>0?m:1);} off[N]=tot;
    for(int a=0;a<tot;a++)par[a]=a;
    for(int y=0;y<L;y++)for(int x=0;x<L;x++){int i=y*L+x; for(int d=0;d<2;d++){int j=d?((y+1)%L)*L+x:y*L+(x+1)%L;
      double *ti=T+i*(long)MAXC,*tj=T+j*(long)MAXC; signed char *si=S+i*(long)MAXC,*sj=S+j*(long)MAXC; int sg=(ap&&d==0&&x==L-1)?-1:1; int ni=nc[i],nj=nc[j],a=0,b=0; double t=0;
      while(1){t+=-log(rnd())*0.5; if(t>=beta)break; while(a<ni&&ti[a]<=t)a++; while(b<nj&&tj[b]<=t)b++;
        int ka=(ni==0)?0:(a==0?ni-1:a-1),kb=(nj==0)?0:(b==0?nj-1:b-1);
        if(si[ka]*sj[kb]==sg)uni(off[i]+ka,off[j]+kb);} } }
    for(int a=0;a<tot;a++){len[a]=0;cx[a]=sx[a]=cy[a]=sy[a]=ct[a]=st[a]=0;fl[a]=0;}
    double M=0;
    for(int i=0;i<N;i++){int n=nc[i];double *t=T+i*(long)MAXC;signed char *sp=S+i*(long)MAXC;int x=i%L,y=i/L;int nn=n>0?n:1;
      for(int k=0;k<nn;k++){int r=find(off[i]+k);double a,b;if(n==0){a=0;b=beta;}else{a=t[k];b=(k+1<n)?t[k+1]:t[0]+beta;}double l=b-a;
        len[r]+=l;M+=sp[k]*l;cx[r]+=l*C[x];sx[r]+=l*Sn[x];cy[r]+=l*C[y];sy[r]+=l*Sn[y];ct[r]+=(sin(w1*b)-sin(w1*a))/w1;st[r]+=(cos(w1*a)-cos(w1*b))/w1;}}
    double W=0,W2=0,Gx=0,Gt=0; for(int a=0;a<tot;a++)if(par[a]==a){double l=len[a];if(l>W)W=l;W2+=l*l;Gx+=cx[a]*cx[a]+sx[a]*sx[a]+cy[a]*cy[a]+sy[a]*sy[a];Gt+=ct[a]*ct[a]+st[a]*st[a];fl[a]=(nxt()>>63)?1:-1;}
    if(sweep>=therm){acc[0]+=W/bV;acc[1]+=(W/bV)*(W/bV)*bV;acc[2]+=W2/bV;acc[3]+=fabs(M)/bV;acc[4]+=M*M/bV;acc[5]+=Gx/2/bV;acc[6]+=Gt/bV;acc[7]+=nk;inb++;
      if(inb==blk){printf("%d",nb++);for(int q=0;q<8;q++){printf(" %.12g",acc[q]/blk);acc[q]=0;}printf("\n");fflush(stdout);inb=0;}}
    sweep++;nk=0;
    for(int i=0;i<N;i++){int n=nc[i];double *t=T+i*(long)MAXC;signed char *sp=S+i*(long)MAXC; if(n==0){sp[0]*=fl[find(off[i])];continue;}
      for(int k=0;k<n;k++)sp[k]*=fl[find(off[i]+k)];
      int m=0; signed char prev=sp[n-1],last=sp[n-1]; for(int k=0;k<n;k++){signed char q=sp[k];if(q!=prev){t[m]=t[k];sp[m]=q;m++;}prev=q;} if(m==0)sp[0]=last; nc[i]=m;nk+=m;}
    if((sweep&15)==0&&difftime(time(0),t0)>secs)break;
  }
  return 0;}
