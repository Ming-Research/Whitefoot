#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <errno.h>
#include <stdint.h>
static void bits(const char*n,long double v){uint64_t m;uint16_t e;memcpy(&m,&v,8);memcpy(&e,(char*)&v+8,2);printf("%s=%04x:%016llx ",n,e,(unsigned long long)m);}
int main(void){
 const char*t[]={"0.253","0.501","2.003","0.001","0.00100000000000000001","9223372036854775.807","9223372036854775.808","0x7FFFFFFFFFFFFF","0.1","0.01","-0.0001","1e-5000","3e-4951","1.9e-4951","1e4932","1.2e4932","0x1.fffffffffffffffep-1","0x","0x.p1","0x1p","+inf","infinity","nan","-nan","nan(12)",".5","5.","1e","0x1p-16445","0x1p-16446","0x1.8p-16446"};
 for(unsigned i=0;i<sizeof t/sizeof*t;i++){char*e;errno=0;volatile long double v=strtold(t[i],&e);int er=errno;printf("%s rest='%s' erange=%d ",t[i],e,er==ERANGE);bits("v",v);volatile long double p=v*1000.0;bits("p",p);bits("c",ceill(p));long long q;long double c=ceill(p);__asm__("fistpll %0":"=m"(q):"t"(c):"st");printf("ms=%lld f64ms=%.0f\n",q,ceil(strtod(t[i],0)*1000.0));}
 volatile long double z=0,i=INFINITY,o=1,mx=strtold("0x1.fffffffffffffffep16383",0);
 bits("0/0",z/z);bits("inf-inf",i-i);bits("1/0",o/z);bits("-1/0",-o/z);bits("0*inf",z*i);bits("ceil-0.5",ceill(-0.5L));bits("1-1",o-o);bits("max+max",mx+mx);puts("");
 volatile long double a=1.0L/41,b=-1.0L/41; printf("%.17Lf|%.17Lf|%.17Lf|%.17Lf|%.0Lf|%.0Lf|%Lf|%Lf\n",a+b,-1e-30L,strtold("1.23",0),strtold("0.1",0)+strtold("0.2",0),0.5L,1.5L,i,z/z);
 printf("maxlen=%d small=%d\n",snprintf(0,0,"%.17Lf",-mx),snprintf(0,0,"%.16445Lf",-mx));
}
