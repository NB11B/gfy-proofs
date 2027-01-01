#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned long limb;
typedef struct { int alloc; int size; limb *d; } Z[1];

extern void __gmpz_init(Z);
extern void __gmpz_clear(Z);
extern int __gmpz_set_str(Z,const char*,int);
extern void __gmpz_addmul(Z,const Z,const Z);
extern void __gmpz_mul(Z,const Z,const Z);
extern void __gmpz_add(Z,const Z,const Z);
extern void __gmpz_sub(Z,const Z,const Z);
extern void __gmpz_set_ui(Z,unsigned long);
extern void __gmpz_set(Z,const Z);
extern void __gmpz_mul_2exp(Z,const Z,unsigned long);
extern void __gmpz_fdiv_r_2exp(Z,const Z,unsigned long);
extern void __gmpz_fdiv_q_2exp(Z,const Z,unsigned long);
extern int __gmpz_tstbit(const Z,unsigned long);
extern size_t __gmpz_sizeinbase(const Z,int);
extern int __gmpz_cmpabs(const Z,const Z);
extern void __gmpz_neg(Z,const Z);

#define init __gmpz_init
#define clear __gmpz_clear
#define N 260
#define __gmpz_sgn(z) ((z)[0].size)

char buf[1000000];

void readz(Z z) {
 init(z);
 if (scanf("%999999s",buf)!=1) {fprintf(stderr,"read error\n");exit(2);}
 if (__gmpz_set_str(z,buf,16)) {fprintf(stderr,"parse error\n");exit(2);}
}

void pack(Z out,Z *a,unsigned long width,int lo,int hi) {
 if(hi-lo==1){__gmpz_set(out,a[lo]);return;}
 int mid=(lo+hi)/2;
 Z left,right;
 init(left);init(right);
 pack(left,a,width,lo,mid);
 pack(right,a,width,mid,hi);
 __gmpz_mul_2exp(right,right,width*(unsigned long)(mid-lo));
 __gmpz_add(out,left,right);
 clear(left);clear(right);
}

// Find first nonzero signed digit. value is interpreted modulo 2^(width*(hi-lo)).
int findbad(const Z value,unsigned long width,int lo,int hi) {
 if(hi-lo==1) return __gmpz_sgn(value)?lo:-1;
 if(__gmpz_sgn(value)==0)return -1;
 int mid=(lo+hi)/2;
 unsigned long bits=width*(unsigned long)(mid-lo);
 Z low,high,base;
 init(low);init(high);
 __gmpz_fdiv_r_2exp(low,value,bits);
 __gmpz_fdiv_q_2exp(high,value,bits);
 if(__gmpz_tstbit(low,bits-1)){
   init(base);
   __gmpz_set_ui(base,1);
   __gmpz_mul_2exp(base,base,bits);
   __gmpz_sub(low,low,base);
   __gmpz_set_ui(base,1);
   __gmpz_add(high,high,base);
   clear(base);
 }
 int ans=findbad(low,width,lo,mid);
 if(ans<0)ans=findbad(high,width,mid,hi);
 clear(low);clear(high);
 return ans;
}

int main(void) {
 int cases;
 if(scanf("%d",&cases)!=1)return 2;
 for(int cs=0;cs<cases;cs++){
  int groups;
  scanf("%d",&groups);
  Z h[32][N],e[32][N];
  Z bound,tmp,maxh,maxe;
  init(bound);init(tmp);init(maxh);init(maxe);
  for(int g=0;g<groups;g++){
   __gmpz_set_ui(maxh,0);__gmpz_set_ui(maxe,0);
   for(int n=0;n<N;n++){
    readz(h[g][n]);
    if(!__gmpz_sgn(maxh)||__gmpz_cmpabs(h[g][n],maxh)>0){
      __gmpz_set(maxh,h[g][n]);
      if(__gmpz_sgn(maxh)<0)__gmpz_neg(maxh,maxh);
    }
   }
   for(int n=0;n<N;n++){
    readz(e[g][n]);
    if(!__gmpz_sgn(maxe)||__gmpz_cmpabs(e[g][n],maxe)>0){
      __gmpz_set(maxe,e[g][n]);
      if(__gmpz_sgn(maxe)<0)__gmpz_neg(maxe,maxe);
    }
   }
   __gmpz_mul(tmp,maxh,maxe);
   __gmpz_mul_2exp(tmp,tmp,8);
   __gmpz_add(bound,bound,tmp);
  }
  unsigned long width=__gmpz_sizeinbase(bound,2)+4;
  Z total,ph,pe,prod;
  init(total);init(ph);init(pe);init(prod);
  for(int g=0;g<groups;g++){
   pack(ph,h[g],width,0,N);
   pack(pe,e[g],width,0,N);
   __gmpz_mul(prod,ph,pe);
   __gmpz_add(total,total,prod);
   for(int n=0;n<N;n++){clear(h[g][n]);clear(e[g][n]);}
  }
  __gmpz_fdiv_r_2exp(total,total,width*(unsigned long)N);
  int bad=findbad(total,width,0,N);
  printf("%d %d %lu\n",cs,bad,width);
  fflush(stdout);
  clear(total);clear(ph);clear(pe);clear(prod);
  clear(bound);clear(tmp);clear(maxh);clear(maxe);
 }
 return 0;
}
