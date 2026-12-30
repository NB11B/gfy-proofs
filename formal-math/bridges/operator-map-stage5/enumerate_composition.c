/*
 * Separate mechanical composition tier.
 * Leaves x, 1, 2. All nine rational operators plus the newly derived unary
 * operators: cos, cosh, sinh, artanh (recurrence n=7), and sin (n=8).
 * Each parameter m bounds the composition expression size.
 * One representative per numerical fingerprint; final level is streamed and
 * every generated expression (including duplicates) is matched.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define G 9
static const double X[G] = {-1.5,-0.75,-0.25,0.0,0.25,0.5,0.75,1.5,3.0};
static const double V[8] = {-3.0,-0.6,0.125,0.375,0.8,1.0,2.0,5.0};

// 1 inv, 2 half, 3 minus, 4 sqr, 5 add, 6 mul, 7 avg, 8 sub, 9 div
// 10-13 derived at n=7; 14 derived at n=8
static const char *ON[] = {"leaf","inv","half","minus","sqr","add","mul","avg","sub","div","cos","cosh","sinh","artanh","sin"};
static const char *CN[] = {"inv","half","minus","sqr","exp","ln","sqrt","sigma","sin","cos","tan","arcsin","arccos","arctan","sinh","cosh","tanh","arsinh","arcosh","artanh"};
static const char *LN[] = {"x","1","2"};

typedef struct { double v[G]; } FP;
typedef struct { uint8_t op, size; uint32_t mask; int32_t l,r; FP f; } Node;
static Node *ns; static size_t nn, nc;
static size_t ls[12], le[12];
static int maxop;

static int unary(int op){return op<=4 || op>=10;}
static int comm(int op){return op>=5 && op<=7;}

static double cat(int id,double x){
 switch(id){
 case 0:return x?1/x:NAN;
 case 1:return x/2;
 case 2:return -x;
 case 3:return x*x;
 case 4:return exp(x);
 case 5:return x>0?log(x):NAN;
 case 6:return x>=0?sqrt(x):NAN;
 case 7:return 1/(1+exp(-x));
 case 8:return sin(x);
 case 9:return cos(x);
 case 10:return fabs(cos(x))<1e-12?NAN:tan(x);
 case 11:return fabs(x)<=1?asin(x):NAN;
 case 12:return fabs(x)<=1?acos(x):NAN;
 case 13:return atan(x);
 case 14:return sinh(x);
 case 15:return cosh(x);
 case 16:return tanh(x);
 case 17:return asinh(x);
 case 18:return x>=1?acosh(x):NAN;
 case 19:return fabs(x)<1?atanh(x):NAN;
 }
 return NAN;
}
static double apply(int op,double a,double b){
 if(!isfinite(a))return NAN;
 double z;
 switch(op){
 case 1:z=a?1/a:NAN;break;
 case 2:z=a/2;break;
 case 3:z=-a;break;
 case 4:z=a*a;break;
 default:
 if(!isfinite(b))return NAN;
 switch(op){
 case 5:z=a+b;break;
 case 6:z=a*b;break;
 case 7:z=(a+b)/2;break;
 case 8:z=a-b;break;
 case 9:z=b?(a/b):NAN;break;
 case 10:z=cos(a);break;
 case 11:z=cosh(a);break;
 case 12:z=sinh(a);break;
 case 13:z=fabs(a)<1?atanh(a):NAN;break;
 case 14:z=sin(a);break;
 default:z=NAN;
 }
 }
 return isfinite(z)?z:NAN;
}
static int combine(int op,int l,int r,FP *o){
 int any=0;
 const FP *a=&ns[l].f;
 const FP *b=r>=0?&ns[r].f:NULL;
 for(int i=0;i<G;i++){
   o->v[i]=apply(op,a->v[i],b?b->v[i]:0);
   if(isfinite(o->v[i]))any=1;
 }
 return any;
}

static uint64_t keyval(double x){
 if(isnan(x))return 0x9e3779b97f4a7c15ULL;
 double z=fabs(x)>1e12 ? copysign(1000+floor(log10(fabs(x))*1000),x) : round(x*1e8);
 if(z==0)z=0;
 uint64_t u;memcpy(&u,&z,8);return u;
}
static uint64_t hfp(const FP *f){
 uint64_t h=1469598103934665603ULL;
 for(int i=0;i<G;i++){h^=keyval(f->v[i]);h*=1099511628211ULL;h^=h>>29;}
 return h?h:1;
}
static int eqfp(const FP*a,const FP*b){
 for(int i=0;i<G;i++)if(keyval(a->v[i])!=keyval(b->v[i]))return 0;
 return 1;
}
typedef struct{uint64_t h;int32_t idx;} Slot;
static Slot *ht;static size_t hc;
static void grow(void);
static int insert(const FP*f,int idx){
 if((nn+1)*10>=hc*7)grow();
 uint64_t h=hfp(f);size_t p=h&(hc-1);
 while(ht[p].h){
  if(ht[p].h==h && eqfp(&ns[ht[p].idx].f,f))return 0;
  p=(p+1)&(hc-1);
 }
 ht[p].h=h;ht[p].idx=idx;return 1;
}
static void grow(void){
 free(ht);hc=hc?hc*2:1024;ht=calloc(hc,sizeof(Slot));
 for(size_t i=0;i<nn;i++){
  uint64_t h=hfp(&ns[i].f);size_t p=h&(hc-1);
  while(ht[p].h)p=(p+1)&(hc-1);
  ht[p].h=h;ht[p].idx=i;
 }
}
static int contained(const FP*f){
 uint64_t h=hfp(f);size_t p=h&(hc-1);
 while(ht[p].h){
  if(ht[p].h==h && eqfp(&ns[ht[p].idx].f,f))return 1;
  p=(p+1)&(hc-1);
 }
 return 0;
}
static void store(Node n){
 if(nn==nc){nc=nc?nc*2:1024;ns=realloc(ns,nc*sizeof(Node));}
 ns[nn++]=n;
}
static double evaln(const Node *n,double x){
 if(n->op==0)return n->l==0?x:(double)n->l;
 double a=evaln(&ns[n->l],x);
 if(unary(n->op))return apply(n->op,a,0);
 double b=evaln(&ns[n->r],x);
 return apply(n->op,a,b);
}
static void fmt(const Node*n,char*b,size_t*p){
 if(n->op==0){*p+=sprintf(b+*p,"%s",LN[n->l]);return;}
 *p+=sprintf(b+*p,"%s(",ON[n->op]);
 fmt(&ns[n->l],b,p);
 if(!unary(n->op)){*p+=sprintf(b+*p,", ");fmt(&ns[n->r],b,p);}
 *p+=sprintf(b+*p,")");
}
static int near(double a,double b){return isfinite(a)&&isfinite(b)&&fabs(a-b)<=1e-9*fmax(1,fabs(b));}
static double CV[20][G];
static FILE *out;
static uint64_t raw,distinct,matches,derivcount;
static int recn, curs, curmax;
static const uint32_t DERIVED=((1u<<9)|(1u<<10)|(1u<<11)|(1u<<12)|(1u<<13));

static void match(const Node*n){
 if(!(n->mask&DERIVED))return;
 for(int u=0;u<20;u++){
  int ok=0,bad=0,outside=0;
  for(int i=0;i<G;i++){
   double a=n->f.v[i],b=CV[u][i];
   if(!isfinite(b)){if(isfinite(a))outside++;continue;}
   if(!isfinite(a))continue;
   if(near(a,b))ok++;else{bad=1;break;}
  }
  if(bad||ok<3)continue;
  int dom=0;for(int i=0;i<G;i++)if(isfinite(CV[u][i]))dom++;
  int self=0;char ops[160]={0};size_t q=0;
  for(int o=1;o<=14;o++)if(n->mask&(1u<<(o-1))){
    if(!strcmp(ON[o],CN[u]))self=1;
  }
  if(self)continue;
  // Stable alphabetical order is restored by the Python analysis.
  for(int o=1;o<=14;o++)if(n->mask&(1u<<(o-1)))q+=sprintf(ops+q,"%s%s",q?";":"",ON[o]);
  int valid=1,vok=0;
  for(int j=0;j<8;j++){
    double a=evaln(n,V[j]),b=cat(u,V[j]);
    if(!isfinite(b)){if(isfinite(a))outside++;continue;}
    if(!isfinite(a))continue;
    if(near(a,b))vok++;else{valid=0;break;}
  }
  if(!valid)continue;
  char b[1024];size_t p=0;fmt(n,b,&p);b[p]=0;
  fprintf(out,"composition_n%d,%d,%d,\"%s\",%s,%s,%s,%d,%d,%d,%d\n",
    recn,recn,n->size,b,ops,CN[u],
    (ok==dom&&!outside)?"strict_on_grid":"domain_restricted",ok,dom,vok,outside);
  matches++;
 }
}

static void consider(int op,int l,int r){
 raw++;
 FP f;
 if(!combine(op,l,r,&f))return;
 uint32_t mask=ns[l].mask|(r>=0?ns[r].mask:0)|(1u<<(op-1));
 Node n={(uint8_t)op,(uint8_t)curs,mask,l,r,f};
 match(&n);
 if(curs==curmax){
   // Deduplicate the final level only for statistics via a separate set below.
   return;
 }
 // insert() may grow; it rebuilds from stored nodes, so do it before storing.
 if(insert(&n.f,(int)nn)){store(n);distinct++;if(mask&DERIVED)derivcount++;}
}

// Hash set for counting distinct final-level fingerprints.
typedef struct{uint64_t h;} FH;
static FH *fh;static size_t fhc;
static void finalhash(const FP*f,uint32_t mask){
 if((distinct+1)*10>=fhc*7){
   size_t oldc=fhc;FH*old=fh;fhc=fhc?fhc*2:1024;fh=calloc(fhc,sizeof(FH));
   for(size_t i=0;i<oldc;i++)if(old[i].h){
     size_t p=old[i].h&(fhc-1);while(fh[p].h)p=(p+1)&(fhc-1);fh[p]=old[i];
   }
   free(old);
 }
 uint64_t h=hfp(f);size_t p=h&(fhc-1);
 while(fh[p].h){if(fh[p].h==h)return;p=(p+1)&(fhc-1);}
 if(contained(f))return;
 fh[p].h=h;distinct++;if(mask&DERIVED)derivcount++;
}

static void consider_final(int op,int l,int r){
 if(curs!=curmax){consider(op,l,r);return;}
 // Every unique fingerprint at the final level is evaluated; duplicate final
 // spellings are still matched to retain alternative operator sets.
 FP f;
 raw++;
 if(!combine(op,l,r,&f))return;
 uint32_t mask=ns[l].mask|(r>=0?ns[r].mask:0)|(1u<<(op-1));
 Node n={(uint8_t)op,(uint8_t)curs,mask,l,r,f};
 match(&n);
 finalhash(&f,mask);
}
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}

static void run(int rn,int mx,FILE*js,int last){
 free(ns);free(ht);free(fh);ns=NULL;ht=NULL;fh=NULL;nn=nc=hc=fhc=0;
 recn=rn;curmax=mx;maxop=rn>=8?14:13;
 ht=calloc(1024,sizeof(Slot));hc=1024;
 ls[0]=0;
 for(int l=0;l<3;l++){
   Node n={0};n.l=l;n.r=-1;
   for(int i=0;i<G;i++)n.f.v[i]=l==0?X[i]:(double)l;
   if(insert(&n.f,(int)nn))store(n);
 }
 le[0]=nn;
 fprintf(js,"  {\"recurrence_n\":%d,\"levels\":[",rn);
 for(curs=1;curs<=mx;curs++){
   double t=now();raw=distinct=matches=derivcount=0;ls[curs]=nn;
   for(size_t i=ls[curs-1];i<le[curs-1];i++){
     for(int u=1;u<=4;u++)consider_final(u,i,-1);
     for(int u=10;u<=maxop;u++)consider_final(u,i,-1);
   }
   for(int a=0;a<curs;a++){
     int b=curs-1-a;
     for(size_t i=ls[a];i<le[a];i++)for(size_t j=ls[b];j<le[b];j++)
       for(int o=5;o<=9;o++){
         if(comm(o)&&(a>b||(a==b&&i>j)))continue;
         consider_final(o,i,j);
       }
   }
   le[curs]=nn;
   double dt=now()-t;
   fprintf(stderr,"composition n=%d size=%d raw=%llu distinct=%llu derived=%llu matches=%llu %.2fs\n",
      rn,curs,(unsigned long long)raw,(unsigned long long)distinct,(unsigned long long)derivcount,(unsigned long long)matches,dt);
   fprintf(js,"%s{\"size\":%d,\"raw\":%llu,\"distinct\":%llu,\"with_derived\":%llu,\"matches\":%llu,\"elapsed_s\":%.3f}",
      curs>1?",":"",curs,(unsigned long long)raw,(unsigned long long)distinct,(unsigned long long)derivcount,(unsigned long long)matches,dt);
   fflush(js);fflush(out);
 }
 fprintf(js,"]}%s\n",last?"":",");
}
int main(int argc,char**argv){
 int mx=argc>1?atoi(argv[1]):5;
 for(int u=0;u<20;u++)for(int i=0;i<G;i++)CV[u][i]=cat(u,X[i]);
 out=fopen("stage5_composition_matches.csv","w");
 fprintf(out,"family,n,size,expr,used_ops,target,domain_status,matched_x_count,domain_x_count,validation_matches,outside_domain_count\n");
 FILE*js=fopen("stage5_composition_stats.json","w");
 fprintf(js,"{\"max_composition_size\":%d,\"runs\":[\n",mx);
 run(7,mx,js,0);run(8,mx,js,1);
 fprintf(js,"]}\n");fclose(js);fclose(out);
 return 0;
}
