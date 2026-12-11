"""Generate vector illustrations directly from the certified cell coordinates."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify_extensions import read, extend, check

def panels(pairs,name,cell,pad,labels,first):
    a,b=pairs
    xlo,xhi=min(x for x,y in a|b),max(x for x,y in a|b)
    height=max(y for x,y in a|b)+1
    width=xhi-xlo+1
    w=width*cell
    h=height*cell
    c=canvas.Canvas(name+'.pdf',pagesize=(2*w+pad+2,h+17),invariant=True)
    c.setAuthor('');c.setTitle(name)
    for i,(tag,shape) in enumerate(zip(labels,pairs)):
        x0=1+(w+pad)*i
        c.setFillColor(HexColor('#172136'));c.setFont('Times-Italic',11)
        c.drawCentredString(x0+w/2,h+5,tag)
        for x,y in sorted(shape):
            xx=x0+(x-xlo)*cell; yy=(height-y-1)*cell+1
            c.setFillColor(HexColor('#21675F' if y<first else '#24344A'))
            c.rect(xx,yy,cell,cell,fill=1,stroke=0)
        c.setStrokeColor(HexColor('#BCC4CA'));c.setLineWidth(.31)
        for k in range(width+1): c.line(x0+k*cell,1,x0+k*cell,1+h)
        for k in range(height+1): c.line(x0,1+k*cell,x0+w,1+k*cell)
        c.setStrokeColor(HexColor('#111C30'));c.setLineWidth(.66)
        for x,y in sorted(shape):
            xx=x0+(x-xlo)*cell; yy=(height-y-1)*cell+1
            for side,(u,v) in enumerate(((x,y-1),(x+1,y),(x,y+1),(x-1,y))):
                if (u,v) not in shape: c.line(*((xx,yy+cell,xx+cell,yy+cell),(xx+cell,yy,xx+cell,yy+cell),(xx,yy,xx+cell,yy),(xx,yy,xx,yy+cell))[side])
    c.showPage();c.save()

small=read('Small')[22]
check(22,*small,strong=True)
panels(small,'pair22',13,39,['P','Q'],0)
seed=read('Seeds')[44]
large=extend(extend(seed,-1),2)
check(58,*large,strong=True)
panels(large,'pair58',9.5,26,['P','Q'],2)
