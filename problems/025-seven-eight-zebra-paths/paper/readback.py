"""Independent reconstruction of the printed starting paths and cuts, using the PDF alone."""
from itertools import pairwise
import sys,re,json
from pathlib import Path
from hashlib import sha256
from pypdf import PdfReader
import pypdfium2 as pdfium

RELEASE = "https://github.com/troytsv/project-lemma/releases/tag/seven-eight-zebra-paths-v1.0.2"
def check(ok,msg):
 if not ok:raise ValueError(msg)
def size(h,n):
 if h==7:return [0,1,1,3,12,29,36,39][n] if n<8 else 6*n
 return [0,1,1,3,12,34,41,48,55][n] if n<9 else 8*n-[7,7,8,9,8,7][n%6]
def face(h,n,p):
 check(len(p)==size(h,n) and len(set(p))==len(p),'length or repeats')
 check(all(0<=i<h and 0<=j<n for i,j in p),'bounds')
 check(all(sorted((abs(a-c),abs(b-d)))==[2,3] for (a,b),(c,d) in pairwise(p)),'jump')
def crossing(h,p,b):
 pi={0:2,2:0,1:3,3:1,4:6,6:4}
 if h==8:pi.update({5:7,7:5})
 real=[(l,r) if l[1]<b else (r,l) for l,r in pairwise(p) if (l[1]<b)!=(r[1]<b)]
 check(sorted(real)==sorted(((r,j),(pi[r],j+3)) for r in pi for j in range(b-3,b)),'cut')
def expand(p,b):
 a=[]
 for i,(r,j) in enumerate(p):
  if i:
   u,k=p[i-1]
   if (k<b)!=(j<b):
    a.extend([(r,j),(u,k+6)] if k<b else [(r,j+6),(u,k)])
  a.append((r,j if j<b else j+6))
 return a
def addr(pair):
 return chr(65+pair[0])+str(pair[1])
def decode(page5,page6):
 cuts=re.findall(r'(?m)^b +((?:[0-9] +){5}[0-9]) *$',page5)
 check(len(cuts)==2,'cut headings')
 cuts=[list(map(int,c.split())) for c in cuts]
 dirs=[list(map(int,row.split())) for row in re.findall(r'(?m)^∆(?:row|column) +([-0-9 ]+)$',page6.replace('−','-'))]
 check(len(dirs)==2 and all(len(r)==8 for r in dirs),'legend')
 check(set(zip(*dirs))=={(i,j) for i in range(-3,4) for j in range(-3,4) if i*i+j*j==13},'directions')
 count=0; nvis=0; ext=0; data={}
 for h,section in [(7,page6.split('Seven rows\n')[1].split('Eight rows\n')[0]),(8,page6.split('Eight rows\n')[1])]:
  data[h]={}
  for line in section.strip().splitlines():
   row=line.split()
   if len(row)==3:
    n=int(row[0]);check(n==len(data[h])+1,'width order')
    data[h][n]=[row[1],row[2].replace('-','')]
   else:
    check(len(row)==1 and row[0].isdigit(),'continuation')
    data[h][n][1]+=row[0]
  check(len(data[h])==(15 if h==7 else 17),'starting widths')
  for n,(start,word) in data[h].items():
   p=[(ord(start[0])-65,int(start[1:]))]
   for t in map(int,word):p.append((p[-1][0]+dirs[0][t],p[-1][1]+dirs[1][t]))
   face(h,n,p);count+=1;nvis+=len(p)
   off=n-(10 if h==7 else 12)
   b=0 if off<0 else cuts[h-7][off]
   data[h][n]=[b,*list(map(addr,p))]
   if b:
    for q in range(1,6):
     crossing(h,p,b);p=expand(p,b);face(h,n+6*q,p);crossing(h,p,b);ext+=1
     if h==7:
      for col in range(b,b+6*q):
       i=p.index((1,col))
       check(0<i<len(p)-1 and p[i-1][0]==p[i+1][0]==3 and (5,col) not in p,'neighbours')
     if (h,n,q)==(7,10,5):
      check([addr(p[i]) for i in [0,126,127,128,239]]==['B0','D22','B19','D16','F1'],'Fig. 4')
      for mask in [0,(1<<30)-1,0x15555555,*[1<<j for j in range(30)]]:
       f=[(5 if r==1 and 5<=c<35 and (mask>>(c-5))%2 else r,c) for r,c in p]
       face(7,40,f)
 check(data[7][9][28:30]==['E0','C3'],'seven-row example')
 print('Recovered',count,'paths,',nvis,'visits,',nvis-count,'jumps,',ext,'insertions')
 return data
def evaluate(pgs):
 check(all('Project Lemma 025' in x and '13 December 2026' in x
           and 'Version 1.0.2' in x for x in pgs),'series')
 body='\n'.join(pgs)
 check(re.search(r'(?ms)^\s*Verification\b.*?^\s*Contributions\.\s+'
                 r'Troy Valiyaparampil.*?^\s*References\s*$',body),'closing sections')
 check('AI systems in OpenAI Codex' in ' '.join(body.split())
       and 'Statements and Declarations' not in ' '.join(body.split()),'contributions')
 p5,=[p for p in pgs if re.search(r'(?m)^b +(?:[0-9] +){5}[0-9] *$',p)]
 (index,p6),=[(i,p) for i,p in enumerate(pgs,1) if re.search(r'(?m)^Seven rows$',p)]
 p6=p6.strip().removesuffix(f'\n{index}')
 paths=decode(p5,p6)
 for a,b,c,d in [('b 5 5','b 4 5','',''),('b 7 8','b 6 8','',''),('','','1 A0 -','1 A0 2'),('','','3 A0 12','3 A0 15'),('','','4 F2','4 F3'),('','','−2 −3 −3 −2','−2 −2 −3 −2')]:
  try:decode(p5.replace(a,b,1),p6.replace(c,d,1))
  except ValueError:continue
  raise ValueError('damage missed '+str((a,b,c,d)))
 print('Rejected six mutations')
 return paths
def main(path):
 rd=PdfReader(path)
 raw=[p.extract_text().replace('\r','') for p in rd.pages]
 a=evaluate(raw)
 doc=pdfium.PdfDocument(path)
 b=evaluate([p.get_textpage().get_text_bounded().replace('\r','') for p in doc])
 check(a==b,'reader disagreement')
 links=[a.get_object()['/A']['/URI'] for p in rd.pages for a in p.get('/Annots',[]) if '/URI' in a.get_object().get('/A',{})]
 check(RELEASE in links,'missing exact release link')
 print('Links',links)
 print('SHA256',sha256(path.read_bytes()).hexdigest())
 return a
if __name__=='__main__':
 path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('paper.pdf')
 result=main(path)
 for h,k in [(7,'seven'),(8,'eight')]:
  source=Path(__file__).resolve().parents[1]/'paths'/(k+'.txt')
  expected={}
  for line in source.read_text(encoding='ascii').splitlines():
   n,b,*p=line.split()
   expected[int(n)]=[int(b),*p]
  check(result[h]==expected,'coordinate table differs from printed appendix')
 print('All decoded paths agree with the coordinate files.')
 if len(sys.argv)>2:Path(sys.argv[2]).write_text(json.dumps(result,indent=1),encoding='utf-8')
